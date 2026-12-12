# Characterizations and Completion of Infomorphisms of Lattice-Theoretic Contexts

Lean formalization accompanying the paper by Levan Tsinadze. The project uses
Lean 4.36.0 and Mathlib v4.36.0. The release tag for the paper is
`characterizations-v1.2`.

## Reading the formalization

The paper starts with an arbitrary function on objects and asks whether it
admits a backward function on attributes satisfying the incidence law.
[Context.lean](CharacterizationsChecks/Context.lean) defines this law and
the two closure operators. In [Completion.lean](CharacterizationsChecks/Completion.lean),
`CompletionConditions` packages the three hypotheses on the prescribed
function and `object_completion_iff` proves the equivalence. The definition
`companion` constructs the normalized attribute map, and
`companions_iff_same_normalization` describes all its alternatives.

[Diamond.lean](CharacterizationsChecks/Diamond.lean) identifies companions
of the identity with sections of a join map. In Example 3.20 the map
from the powerset of three points onto the five-element diamond has
sections, but none preserves binary joins.
[DiamondCount.lean](CharacterizationsChecks/DiamondCount.lean) proves
that there are exactly four companions.

[COVERAGE.md](COVERAGE.md) maps the manuscript's numbered results and examples
to their Lean declarations and explains the scope of the formalization.

## Building

Install [elan](https://github.com/leanprover/elan) and run the following
from the repository root. Lake reads the pinned dependencies in
[lake-manifest.json](lake-manifest.json).

```sh
cd characterizations
lake build
```

The build checks both [CharacterizationsChecks.lean](CharacterizationsChecks.lean)
and [CharacterizationsMathlib.lean](CharacterizationsMathlib.lean). The latter
includes the Mathlib interfaces and examples.

## Verifying the proofs

After the build, run the following in the same directory to print the axiom
dependencies and replay the compiled proofs with Lean's kernel.

```sh
lake env lean AxiomAudit.lean
lake env leanchecker --fresh --verbose CharacterizationsMathlib
```

The [audit record](formalization-checks.json) lists the checked declarations,
their axiom dependencies and the source hashes. The theorem count includes
helper lemmas.
