"""Build the formalization, audit theorem axioms, and replay Lean's kernel.

Run from this directory with the existing project Python environment.
This script creates a Lean command file; Lean performs the proof checks.
The declaration index is a source index, not a substitute for elaboration.
"""

from __future__ import annotations

import hashlib
import json
import shutil
from pathlib import Path
import re
import subprocess


def declarations(source: Path) -> list[dict[str, str | int]]:
    """Index explicitly named declarations in this project's Lean files.

    The source uses one declaration per header and named namespaces.
    Anonymous instances and generated names are outside this index.
    """
    namespaces: list[str] = []
    found: list[dict[str, str | int]] = []
    for line_number, line in enumerate(source.read_text().splitlines(), 1):
        opened = re.fullmatch(r"namespace (\S+)", line)
        closed = re.fullmatch(r"end (\S+)", line)
        declaration = re.match(
            r"(?:@\[[^\]]+\]\s+)*(?:noncomputable\s+)?"
            r"(theorem|lemma|abbrev|def|instance|structure|inductive)"
            r"\s+([\w.]+)",
            line,
        )
        if opened:
            namespaces.append(opened.group(1))
        elif closed:
            assert namespaces.pop() == closed.group(1), source
        elif declaration:
            found.append({
                "name": ".".join(namespaces + [declaration.group(2)]),
                "kind": (
                    "theorem" if declaration.group(1) in {"theorem", "lemma"}
                    else "definition"
                ),
                "file": str(source),
                "line": line_number,
            })
    assert not namespaces, source
    return found


def run_check(project: Path, args: list[str], log_name: str) -> str:
    """Run a Lean command, save all output, and fail on a nonzero exit."""
    result = subprocess.run(
        args, cwd=project, text=True,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False,
    )
    (project / log_name).write_text(result.stdout)
    if result.returncode:
        raise RuntimeError(f"{args}: see {log_name}\n{result.stdout}")
    return result.stdout


def main() -> None:
    """Verify all indexed proofs and write reproducible, hashed evidence."""
    if not __debug__:
        raise RuntimeError("Run without -O so the audit checks are active.")
    project = Path(__file__).resolve().parent
    sources = sorted(project.glob("BondChecks*.lean"))
    sources += sorted((project / "CharacterizationsChecks").glob("*.lean"))
    initial_hashes = {
        path: hashlib.sha256(path.read_bytes()).hexdigest()
        for path in sources
    }
    inventory = [entry for path in sources for entry in declarations(path)]
    names = [str(entry["name"]) for entry in inventory]
    assert len(names) == len(set(names)), "Duplicate theorem name"
    for source in sources:
        text = source.read_text()
        assert not re.search(r"\b(sorry|admit|sorryAx|native_decide)\b", text)
        assert not re.search(r"^\s*(axiom|unsafe)\b", text, re.MULTILINE)
        assert all(len(line) <= 100 for line in text.splitlines()), source
    audit = project / "AxiomAudit.lean"
    audit.write_text(
        "import BondChecksFactorization\n\n"
        + "\n".join(f"#print axioms {name}" for name in names) + "\n"
    )
    lake = shutil.which("lake")
    if lake is None:
        raise RuntimeError("Install elan and add its bin directory to PATH.")
    build = run_check(project, [lake, "build"], "formalization-build.log")
    output = run_check(
        project, [lake, "env", "lean", audit.name], "axiom-audit.log"
    )
    reports: dict[str, list[str]] = {}
    pattern = (
        r"'([^']+)' (?:does not depend on any axioms"
        r"|depends on axioms:\s*\[([^\]]*)\])"
    )
    for match in re.finditer(pattern, output, flags=re.DOTALL):
        reports[match.group(1)] = [
            item.strip() for item in (match.group(2) or "").split(",")
            if item.strip()
        ]
    assert set(reports) == set(names), (set(names) - set(reports))
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for name, axioms in reports.items():
        assert set(axioms) <= allowed, (name, axioms)
    replay = run_check(
        project,
        [lake, "env", "leanchecker", "--fresh", "--verbose",
         "BondChecksFactorization"],
        "formalization-kernel-replay.log",
    )
    version = run_check(
        project, [lake, "env", "lean", "--version"], "lean-version.log"
    ).strip()
    assert all(
        hashlib.sha256(path.read_bytes()).hexdigest() == expected
        for path, expected in initial_hashes.items()
    ), "Source changed while the audit was running"
    for entry in inventory:
        entry["file"] = str(Path(str(entry["file"])).relative_to(project))
    manifest = json.loads((project / "lake-manifest.json").read_text())
    mathlib, = (p for p in manifest["packages"] if p["name"] == "mathlib")
    pin = (project / "lean-toolchain").read_text().strip()
    expected = pin.split(":")[-1].removeprefix("v")
    if not version.startswith(f"Lean (version {expected},"):
        raise RuntimeError(f"Expected {pin}, got {version}")
    mathlib_dir = project / manifest["packagesDir"] / "mathlib"
    revision = subprocess.check_output(
        ["git", "-C", str(mathlib_dir), "rev-parse", "HEAD"], text=True
    ).strip()
    if revision != mathlib["rev"]:
        raise RuntimeError("Mathlib checkout differs from lake-manifest.json")
    evidence = {
        "root_module": "BondChecksFactorization",
        "lean_version": version,
        "theorem_count": sum(x["kind"] == "theorem" for x in inventory),
        "audited_declaration_count": len(names),
        "theorems": [x for x in inventory if x["kind"] == "theorem"],
        "declarations": inventory,
        "axioms": reports,
        "allowed_standard_axioms": sorted(allowed),
        "build_passed": "Build completed successfully" in build,
        "kernel_replay_exit_code": 0,
        "kernel_replay_output": replay.strip(),
        "kernel_replay_is_independent_implementation": False,
        "source_scan_passed": True,
        "mathlib_dependency": True,
        "mathlib_version": mathlib["inputRev"],
        "mathlib_revision": revision,
        "sources_sha256": {
            str(path.relative_to(project)):
                hashlib.sha256(path.read_bytes()).hexdigest()
            for path in sources + [
                audit, project / "lakefile.toml",
                project / "lake-manifest.json", project / "lean-toolchain",
            ]
        },
        "scope_warning": (
            "See COVERAGE.md. Theorem count includes helper lemmas; "
            "it is not the number of manuscript proofs. "
            "Successful elaboration does not mechanically certify the "
            "human correspondence between LaTeX and Lean."
        ),
    }
    (project / "formalization-checks.json").write_text(
        json.dumps(evidence, indent=2) + "\n"
    )
    count = evidence["theorem_count"]
    print(f"PASS: {count} theorems, {len(names)} declarations; kernel replay")


if __name__ == "__main__":
    main()
