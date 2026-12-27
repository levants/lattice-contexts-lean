# Scale Measures between Lattice-Theoretic Contexts

Lean supplement to *Scale Measures between Lattice-Theoretic Contexts:
Limits and Colimits of Object Maps* by Levan Tsinadze. Version `scalemeasures-v1.4`.

[Reductions](ScaleChecks/Reductions.lean) checks the column test, both
component counits, the normalized criterion on all source elements,
the surjective closure adjunction, the kernel of the induced bond and
the closed values of the coequalizer mediator.

The [statement map](COVERAGE.md) connects the manuscript to the proofs.
Start with [Basic](ScaleChecks/Basic.lean) for the definition of a scale
measure. [Bridge](ScaleChecks/Bridge.lean) checks agreement with ordinary
scale measures after forgetting the orders. [Realization](ScaleChecks/Realization.lean)
orders prescribed closure fibers. For the existence criteria see
[Equalizers](ScaleChecks/Equalizers.lean), [Restriction](ScaleChecks/Restriction.lean)
and [Products](ScaleChecks/Products.lean). [Coequalizers](ScaleChecks/Coequalizers.lean)
constructs the object quotient. The extent and bond universal properties are
in [ExtentQuotient](ScaleChecks/ExtentQuotient.lean) and
[Preservation](ScaleChecks/Preservation.lean).

[PointMaps](ScaleChecks/PointMaps.lean) separates direct images of point
maps from scale measures on powersets. [Reflected](ScaleChecks/Reflected.lean)
checks when reflected extents recover the normalized map.
[Inherited](ScaleChecks/Inherited.lean) treats inherited equalizers and
the eight-element example. [SmallLimits](ScaleChecks/SmallLimits.lean)
and [SmallColimits](ScaleChecks/SmallColimits.lean) prove the diagram
criteria. SmallColimits also checks the hom-set adjunction with the
identity projection and its naturality. [BondColimits](ScaleChecks/BondColimits.lean) checks preservation
and [Chain](ScaleChecks/Chain.lean) gives a chain without a colimit.

## Reproduction


Use Elan, Git and Ruby with its standard library. Run from this directory,
with the checked-in Lean 4.37.0 toolchain and Mathlib manifest. On a clean
checkout fetch the matching Mathlib cache first.

```sh
lake exe cache get
lake build --wfail
ruby audit.rb
lake env leanchecker --fresh --verbose ScaleChecks
```

The audit checks the coverage tables against the released inventory, scans
proof sources, verifies file hashes and asks Lean for the axioms of named
declarations and mapped dependencies. The only accepted axioms are
`propext`, `Classical.choice` and `Quot.sound`. The full entry point imports
every proof module. The replay command checks the transitive environment.

With a local copy of the paper, set `PAPER_ROOT` to the directory containing
`scalemeasures.tex` and `PAPER_AUX` to the path of the built
`scalemeasures.aux` when running the audit. This checks the active formal
statements, labels, and numbered equations. The inventory records hashes of individual
statements, including examples, and of the expanded TeX through the
last section before the declarations, including proofs and displays.
After reviewing changes to the correspondence, maintainers can regenerate
the manifest and report with `ruby audit.rb --refresh` in manuscript mode.
Prose and proofs in the article still require human review.

[Provenance](provenance.json) pins the unchanged background modules from
the two companion projects. No sibling repositories or local paths are
required to build the release. The supplement includes no manuscript.
