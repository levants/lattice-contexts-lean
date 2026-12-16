# Limits and Colimits of Lattice-Theoretic Contexts: Bonds and Infomorphisms

Lean supplement for Levan Tsinadze's manuscript. Release
[bondinfolimits-v1.2](https://github.com/levants/lattice-contexts-lean/tree/bondinfolimits-v1.2/bondinfolimits).

Use the project directory, Lean and Mathlib 4.37.0, and Ruby with its
standard library. Lake retrieves the pinned dependencies on first use.

```sh
lake exe cache get
lake build
ruby audit.rb
```

The first command fetches the Mathlib cache and is optional. The audit
builds the root, checks all 50 formal units in `coverage-manifest.json`,
regenerates `AxiomAudit.lean`, prints transitive axiom dependencies, and
runs `lake env leanchecker --fresh --verbose LimitsChecks`. It regenerates
`formalization-checks.json` and three local logs. No LaTeX tree is needed.
The default standalone comparison uses the ordered list of labels in
`statement-labels.json`. To compare against the manuscript inputs as well,
run `PAPER_ROOT=/path/to/unpacked-paper ruby audit.rb` with the directory
containing `bondinfolimits.tex`. The in-paper layout is detected automatically.
See [COVERAGE.md](COVERAGE.md) for universe conventions and the distinction
between proof checking and the interpretation of the manuscript.

## Source provenance

The seven BondChecks modules and six CharacterizationsChecks modules
are vendored from the companion project at tag `bondcatpownorms-v1.5`.
See `provenance.json` for individual GitHub paths and checked SHA-256 hashes.

## Modules

| Module | Checked content |
| --- | --- |
| `Order` | Indexed joins/meets and join-closed carrier lattice |
| `Products` | Coordinate/synchronized contexts and unique bond product mediator |
| `Equalizers` | Restricted context, column comparison, monic inclusion, unique lift |
| `Functional` | Bottom-filled insertion, joins, combined pairs and uniqueness |
| `Compatibility` | Dual coproducts, functional universal properties, normalization |
| `SupCorrespondence` | Closed-extent adjunction and inverse hom-set constructions |
| `Canonical` | Opposite-order context and inverse comparison bonds |
| `Quotient` | Quotient products/equalizers and induced-bond compatibility |
| `Regression` | Three-point powerset and the ambient/internal meet distinction |
| `Categorical` | Mathlib limit cones, completeness, cocompleteness, quotient transfer, equivalence |
| `ConceptsAndZero` | Concept-pair complete lattice, join-preserving category, products/coproducts, zero object |
| `FunctionalCarriers` | Object equalizer and attribute coequalizer of complete join maps |
| `FunctionalEqualizers` | Restricted incidence, limiting fork and all small limits in the join-preserving category |
| `FunctionalCompleteness` | Transpose self-duality, explicit coequalizers, and all small colimits |
| `EqualizerChain` | The two finite chains, join-preserving arrows and equality of their induced bonds |
| `ProductPreservation` | Preservation of small products and coproducts by the induced-bond functor |
| `EqualizerNonpreservation` | Failure of equalizer preservation and its dual on the transposed pair |
| `MonicInjection` | Probe and injectivity of the object component |
| `QuotientColumns` | Complete orders on fibers |
| `UnrestrictedEqualizers` | Set quotient and inherited object joins |
| `EqualizerCriterion` | Arbitrary realizations, equivalent criteria and atoms |
| `ChuEqualizer` | Full subcategory, ambient equalizer, realization and preservation |
| `RowSeparation` | Forced joins and free power-set tests |
| `WideEqualizers` | Internal equalizers, maximality and dual rigidity |
| `WideProducts` | One-sided products and coproducts, maximality, binary obstructions and completeness rigidity |
| `WidePreservation` | Preservation of one-sided products and coproducts by the induced-bond functor |
| `BondPreservation` | Preservation at a fixed target |
| `FixedTarget` | Boolean obstruction, separated objects and canonical ranges |

`⊑` denotes the paper's `≤`. `Dual` retains the opposite attribute order.
Index types may be empty, and `JoinClosed` does not assume ambient-meet
closure. Small-diagram universes and the verification boundary are
specified in the coverage report.
