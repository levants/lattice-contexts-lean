# Lattice-Theoretic Bonds: Functional Normalization and Image Factorization

Lean formalization accompanying the paper by Levan Tsinadze.
Release `bondcatpownorms-v1.15` pins Lean 4.37.0, Mathlib v4.37.0
and the dependency revisions in [lake-manifest.json](lake-manifest.json).
Each paper in the containing repository is an independent Lake project.

## Reading the proofs

Start with the definition of `Bond` and the maps `Info.induced` and
`Bond.representative` in [BondChecks.lean](BondChecks.lean). For the image
construction, follow `Image`, `imageContext`, `factor` and `inclusion` in
[BondChecksImage.lean](BondChecksImage.lean). The comparison with the
polarity of the relation, the closed relational fibers and the finite example are in
[BondChecksCarrierModels.lean](BondChecksCarrierModels.lean).
[RESULTS.md](RESULTS.md) gives the manuscript number and source location
of each result and links to the Lean declarations. [COVERAGE.md](COVERAGE.md)
explains carriers, universes, examples and the scope of the audit.

| Source | Content |
| --- | --- |
| [BondChecks.lean](BondChecks.lean) | Bonds, composition, representatives, normalization, quotient hom-sets |
| [BondChecksComparison.lean](BondChecksComparison.lean) | Principal ideals, power translations, comparison bonds, profile and dual-bond tests |
| [BondChecksExamples.lean](BondChecksExamples.lean) | Composition table, separating examples, concept adjunction, companion kernel |
| [BondChecksClassical.lean](BondChecksClassical.lean) | Arbitrary classical bonds, lifting/recovery, direct images, classical comparisons |
| [BondChecksCategory.lean](BondChecksCategory.lean) | Mathlib categories, functors, natural isomorphisms, adjunctions, quotient equivalence |
| [BondChecksComplete.lean](BondChecksComplete.lean) | Concept-context equivalence, strict transpose and normalized categories, exact negative results |
| [BondChecksRevision.lean](BondChecksRevision.lean) | Sup equivalences, one-component tests, classical power square, terminality variants |
| [BondChecksSubcontexts.lean](BondChecksSubcontexts.lean) | Subcontext constructions, join/meet formulas, direct monic/epic cancellation, Mathlib Mono/Epi |
| [BondChecksMonics.lean](BondChecksMonics.lean) | Equal composite generators, two-element probe bonds, kernel relations, and the full Mathlib Mono characterization |
| [BondChecksBalanced.lean](BondChecksBalanced.lean) | Epic kernels, monic/epic closure characterizations, isomorphism tests, explicit inverse bonds, Mathlib IsIso and Balanced |
| [BondChecksImage.lean](BondChecksImage.lean) | Image complete lattice, restricted context, explicit epi–mono factorization, monic-source isomorphism, target restriction criterion |
| [BondChecksUniqueness.lean](BondChecksUniqueness.lean) | Equal image carriers, image comparison isomorphism, unique commuting factorization isomorphism |
| [BondChecksSubobjects.lean](BondChecksSubobjects.lean) | Selected concept rows, identity test, subobject order isomorphism and two-point example |
| [BondChecksFactorization.lean](BondChecksFactorization.lean) | Strong bond uniqueness, restriction criterion, unique diagonals, Mathlib factorization and lifting classes |
| [BondChecksCarrierModels.lean](BondChecksCarrierModels.lean) | Recognition of direct images, comparison with the polarity factorization, and the three-point image |
| [CharacterizationsChecks/](CharacterizationsChecks/) | Six copied and rebuilt companion foundation modules |

## Examples on the original carriers

In [BondChecksComplete.lean](BondChecksComplete.lean), the total context
on two copies of the powerset of a singleton models the example after
Proposition 7.9. Its normalized identity is constant at the full set.
The proof of `total_identity_not_preservesJoins` tests the empty family.

For Example 7.10, `rowTestSource` has one object and two attributes.
The map `rowTestPoint` selects the first target object. Both columns of
`rowTestBond` are represented by the first source attribute. No target
point realizes its full row. The empty subset does in the power context,
as checked by `rowTestBond_power_witness`. The earlier empty-incidence
example remains a separate regression test.

## Direct images on power contexts

The last paragraph of Section 6.2 concerns a specified pair of maps.
In `BondChecks.DirectImages`, `onSets` reads a map on predicates as a
map on Mathlib sets. The lemma `onSets_eq_image_iff` proves that both
representations give the same direct image for each function.
Then `lift_iff` applies the union and singleton tests to both components.
Corollary 11.1 asks whether a bond admits *some* such pair. That test
is `represented_iff`.

## Factoring through a target restriction

For Corollary 10.15, see the namespace `BondChecks.RestrictionChecks` in
[BondChecksImage.lean](BondChecksImage.lean). Start with `row_iff`, which
compares a row generator with the closure of a chosen target object.
Then `factors_iff` constructs a factor from the row witnesses, and
`factor_epi_iff` characterizes epicity of any such factor. The last two
steps are `least_closed` and `bottom_restriction_example`. They explain
why the least carrier assertion requires closed objects.

The same declarations accept any row index map `e` satisfying the
incidence identity, provided both contexts are given. For Corollary 10.16
on arbitrary monics see [BondChecksFactorization.lean](BondChecksFactorization.lean).
Within `BondChecks.FactorizationChecks`, `image_least` gives the unique
comparison into the proposed subobject. The two concrete tests are
`factors_through_mono_iff` and `mono_factor_epi_iff`. They use
`closed_image_range` to remove the closure from the image of the monic.

The observations following Corollaries 10.15 and 10.16 are in
[BondChecksCarrierModels.lean](BondChecksCarrierModels.lean).
The namespace `BondChecks.ImageChecks.Regression` uses both Table 1
bonds. See `three_lower_factor`, `three_full_factor` and
`three_endpoint_no_factor` for the three factorization tests.
The general computation of the image of a restriction is
`BondChecks.RestrictionChecks.inclusion_image`.

In `BondChecksFactorization.lean`, `BondChecks.SupComparison.factors_through_injective_iff`
proves the range test directly for join-preserving maps. The lemmas
`sup_map`, `sup_image` and `sup_map_injective` compare this test with the
map on closed extents, its range in the target and the monic hypothesis.

## Comparing the middle contexts

The paragraph following Theorem 10.13 uses the two bonds in (10.2).
In `BondChecks.PolarityFactors`, `toPolarity` uses the restricted
target incidence and `toImage` uses the original relation. They have
different endpoints. The equality of intent closures in (10.1) is
`BondChecks.ImageChecks.factor_target_closure`. The lemma
`left_unit_incidence` applies the left identity law to the underlying
relations. The four equations in (10.3) are proved together in
`comparison_equations`. The first two define `polarityIso`, and the
other two identify it with the unique comparison in `image_comparison`.

For Table 1, `three_image_values` computes the image and
`three_no_object_bijection` shows that the object carriers cannot
be in bijection. The category in which the comparison is invertible
is essential here.

## Reproducing the verification

Install [elan](https://github.com/leanprover/elan), Git and Python 3.9 or newer.
From the directory containing this README, run

```sh
lake build
python3 audit_xg.py
```

Lake uses the checked-in manifest. A first build needs access to the
pinned dependencies or their caches. The default target imports every
local proof module, including the six bundled companion foundations.
The audit checks the running Lean version and Mathlib commit against
the pins. It indexes explicitly named declarations, checks their axiom
dependencies and replays the root and its imports in a fresh Lean kernel
environment. Anonymous instances and compiler-generated declarations
are outside the source index. The kernel checks them with their modules.
[formalization-checks.json](formalization-checks.json) records the versions,
source hashes and dependencies by declaration. It can be regenerated by
the two commands above. To run the two kernel checks separately, use

```sh
lake env lean AxiomAudit.lean
lake env leanchecker --fresh --verbose BondChecksSubobjects
```

The theorem list and proofs can be checked independently of TeX. To
regenerate [coverage-checks.json](coverage-checks.json) and the result
guide, first compile the matching paper to produce its auxiliary file,
then supply its source directory. The audit scripts use the Python
standard library.

```sh
python3 coverage_xg.py --manuscript /path/to/extracted-paper
```

The coverage command checks all active inputs and hashes the statements
and proof blocks. The mathematical interpretation of each declaration is
recorded in [coverage-manifest.json](coverage-manifest.json).


## Subobjects and point restrictions

In [BondChecksSubobjects.lean](BondChecksSubobjects.lean), the predicate
`JoinImages.Admissible` requires closed elements and closure under joins
computed by applying the target closure to an ambient supremum. This
includes the empty supremum. The order on the subtype is inherited.
`selected_concept_row` identifies the classical concept of a retained
extent via its two principal ideals and verifies that its intent is
exactly the corresponding row of the restricted incidence.
`embed_image` verifies the range of the restriction with unchanged
attributes. `order_test` reads factorization as inclusion, and
`classification` gives the order isomorphism on Mathlib's `Subobject`.

For the inequality polarity, `TwoPoints.pointExtents` identifies the
extents of a restriction with all predicates on the retained points.
`no_point_restriction` rules out a bijection with the three-element
chain by counting. `chain_range` realizes the chain in the power context.
