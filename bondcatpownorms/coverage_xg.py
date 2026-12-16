"""Match every manuscript result and proof block to audited Lean code.

The manifest records a reviewed mathematical correspondence. This script
checks completeness, declaration existence, source hashes, and proof-block
ownership; it does not infer mathematical equivalence from prose.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re


KINDS = "definition|theorem|lemma|proposition|corollary|example|remark"
RESULTS = {"theorem", "lemma", "proposition", "corollary", "example"}


def active_files(root: Path) -> list[Path]:
    """Collect existing local inputs in manuscript reading order."""
    found: list[Path] = []

    def visit(path: Path) -> None:
        """Visit one source and its recursively included files."""
        if path in found:
            return
        found.append(path)
        for name in re.findall(r"\\input\{([^}]+)\}", path.read_text()):
            visit(root / (name if name.endswith(".tex") else name + ".tex"))

    visit(root / "bondcatpownorms.tex")
    return found


def digest(text: str) -> str:
    """Return a content digest of one exact LaTeX source block."""
    return hashlib.sha256(text.encode()).hexdigest()


def main() -> None:
    """Check all coverage contracts and generate the linked result table."""
    if not __debug__:
        raise RuntimeError("Run without -O so the coverage checks are active.")
    project = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--manuscript", type=Path, default=project.parents[1],
        help="Directory containing bondcatpownorms.tex and its inputs.",
    )
    root = parser.parse_args().manuscript.resolve()
    if not (root / "bondcatpownorms.tex").is_file():
        parser.error("Use --manuscript to select the extracted TeX sources.")
    manifest = json.loads((project / "coverage-manifest.json").read_text())
    expected_counts = manifest["expected_counts"]
    audit = json.loads((project / "formalization-checks.json").read_text())
    assert manifest["root_module"] == audit["root_module"]
    declarations = {item["name"]: item for item in audit["declarations"]}

    def declaration_link(name: str) -> str:
        """Link a fully qualified declaration to its audited source line."""
        record = declarations[name]
        target = f"{record['file']}#L{record['line']}"
        return f"[`{name}`]({target})"
    contracts = manifest["results"] + manifest["deferred_results"]
    entries = {item["label"]: item for item in contracts}
    assert len(entries) == len(contracts), "Duplicate result"
    for item in contracts + manifest["supplementary"] + manifest[
        "deferred_displays"
    ]:
        assert item["declarations"], item
        assert set(item["declarations"]) <= declarations.keys(), item
    for name, expected in audit["sources_sha256"].items():
        assert digest((project / name).read_text()) == expected, name
    assert audit["build_passed"] and audit["source_scan_passed"]
    assert audit["kernel_replay_exit_code"] == 0
    statement_re = re.compile(
        rf"\\begin\{{({KINDS})\}}.*?\\end\{{\1\}}", re.DOTALL
    )
    proof_re = re.compile(r"\\begin\{proof\}.*?\\end\{proof\}", re.DOTALL)
    units: list[dict[str, str | list[str] | int]] = []
    active = active_files(root)
    deferred = [root / name for name in manifest["deferred_sources"]]
    assert not set(active) & set(deferred), "Deferred source is active"
    assert len(set(deferred)) == len(deferred), "Duplicate deferred source"
    files = active + deferred
    displays = []
    for path in files:
        text = path.read_text()
        scope = "active" if path in active else "deferred"
        if scope == "deferred":
            display_re = re.compile(
                r"\\begin\{(equation|align)\}.*?\\end\{\1\}",
                re.DOTALL,
            )
            for display in display_re.finditer(text):
                labels = re.findall(r"\\label\{([^}]+)\}", display.group())
                assert len(labels) == 1, path
                displays.append({
                    "label": labels[0],
                    "file": str(path.relative_to(root)),
                    "display_sha256": digest(display.group()),
                })
        blocks = list(statement_re.finditer(text))
        local = []
        for block in blocks:
            labels = re.findall(r"\\label\{([^}]+)\}", block.group())
            assert labels, path
            item = {
                "kind": block.group(1), "label": labels[0],
                "scope": scope,
                "aliases": labels[1:], "file": str(path.relative_to(root)),
                "line": text[:block.start()].count("\n") + 1,
                "statement_sha256": digest(block.group()), "proofs": [],
            }
            local.append(item)
        for proof in proof_re.finditer(text):
            preceding = [i for i, b in enumerate(blocks)
                         if b.end() <= proof.start()]
            assert preceding, path
            item = local[preceding[-1]]
            assert item["kind"] in RESULTS, item
            item["proofs"].append(digest(proof.group()))
        units += local
    results = [item for item in units if item["kind"] in RESULTS]
    assert {item["label"] for item in results} == entries.keys()
    proof_count = sum(len(item["proofs"]) for item in results)
    active_results = [i for i in results if i["scope"] == "active"]
    deferred_results = [i for i in results if i["scope"] == "deferred"]
    active_proofs = sum(len(i["proofs"]) for i in active_results)
    deferred_proofs = sum(len(i["proofs"]) for i in deferred_results)
    assert len(active_results) == expected_counts["active_results"]
    assert active_proofs == expected_counts["active_proofs"]
    assert len(deferred_results) == expected_counts["deferred_results"]
    assert deferred_proofs == expected_counts["deferred_proofs"]
    display_entries = {i["label"]: i for i in manifest["deferred_displays"]}
    assert len(displays) == len(display_entries)
    assert len(displays) == expected_counts["deferred_displays"]
    assert {i["label"] for i in displays} == display_entries.keys()
    assert all(len(item["proofs"]) <= 1 for item in results)
    aux_path = root / "bondcatpownorms.aux"
    if not aux_path.exists():
        parser.error("Compile the selected manuscript to generate its .aux.")
    aux = aux_path.read_text()
    # A stale or incomplete auxiliary file must not silently drop a number.
    compiled = dict(re.findall(r"\\newlabel\{([^}]+)\}\{\{([^}]+)\}", aux))
    required = {i["label"] for i in units if i["scope"] == "active"}
    required.update(i["label"] for i in manifest["supplementary"]
                    if "label" in i)
    missing = required - compiled.keys()
    if missing:
        parser.error(f"Missing compiled labels: {sorted(missing)}")
    lines = [
        "# Complete result correspondence", "",
        f"Active manuscript: {len(active_results)} results, "
        f"{active_proofs} local proofs.",
        "Each entry gives the numbered statement and its Lean declarations.",
        "Definitions and remarks are listed in `coverage-checks.json`.",
        "The correspondence notes are a reviewed translation contract,",
        "not a theorem proved by parsing the LaTeX source.", "",
        "| Result | Lean declarations | Correspondence |",
        "| --- | --- | --- |",
    ]
    for item in results:
        if deferred_results and item is deferred_results[0]:
            lines += [
                "", f"## Deferred subcontexts: {len(deferred_results)} "
                "results", "",
                "Source labels identify results independently of preview",
                "numbering. Both ordinary and fixed-point cases are checked.",
                "", "| Result | Lean declarations | Correspondence |",
                "| --- | --- | --- |",
            ]
        entry = entries[item["label"]]
        number = compiled.get(item["label"])
        title = item["kind"].capitalize()
        if item["scope"] == "deferred":
            title += " `" + item["label"] + "`"
        if number:
            title += " " + number
        elif entry.get("number"):
            title += " " + entry["number"]
        location = f"{item['file']}:{item['line']}"
        links = [declaration_link(name) for name in entry["declarations"]]
        lines.append(
            f"| {title} (`{location}`) | " + "; ".join(links)
            + " | " + entry["correspondence"] + " |"
        )
    if displays:
        lines += ["", "## Deferred display correspondence", ""]
    for display in displays:
        entry = display_entries[display["label"]]
        lines.append("- `" + display["label"] + "`: " + ", ".join(
            f"`{name}`" for name in entry["declarations"]
        ) + ".")
    lines += ["", "## Supplementary claims", ""]
    for item in manifest["supplementary"]:
        lines.append("- " + item["topic"] + ": " + ", ".join(
            declaration_link(name) for name in item["declarations"]
        ) + ".")
    (project / "RESULTS.md").write_text("\n".join(lines) + "\n")
    evidence = {
        "formal_environment_count": len(units),
        "formal_result_count": len(results),
        "local_proof_block_count": proof_count,
        "covered_result_count": len(entries),
        "covered_local_proof_block_count": proof_count,
        "active_result_count": len(active_results),
        "active_local_proof_block_count": active_proofs,
        "deferred_result_count": len(deferred_results),
        "deferred_local_proof_block_count": deferred_proofs,
        "deferred_display_count": len(displays),
        "deferred_sources_excluded_from_active_manuscript": True,
        "deferred_displays": displays,
        "unmapped_results": [], "unmapped_proof_blocks": [],
        "human_correspondence_review_required": True,
        "units": units,
        "coverage_manifest_sha256": digest(
            (project / "coverage-manifest.json").read_text()
        ),
        "formalization_evidence_sha256": digest(
            (project / "formalization-checks.json").read_text()
        ),
        "manuscript_sources_sha256": {
            str(path.relative_to(root)): digest(path.read_text())
            for path in files
        },
    }
    (project / "coverage-checks.json").write_text(
        json.dumps(evidence, indent=2) + "\n"
    )
    print(
        f"PASS: active {len(active_results)} results, {active_proofs} "
        f"proofs; deferred {len(deferred_results)} results, "
        f"{deferred_proofs} proofs, {len(displays)} labelled displays"
    )


if __name__ == "__main__":
    main()
