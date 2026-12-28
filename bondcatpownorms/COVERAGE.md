# Correspondence between the paper and Lean

[RESULTS.md](RESULTS.md) lists all 52 numbered results. The manuscript gives 50
local proofs. Lemma 6.2 and Theorem 6.3 use Lemma 3.10 and Proposition 4.10
of the companion paper, respectively. Both results are also checked in Lean.
Ten definitions and one remark are indexed separately in [coverage-checks.json](coverage-checks.json).
The declaration count in the audit also includes foundational lemmas,
helper results and data definitions.

## Hypotheses

The lattice foundations use `Lean.Order.CompleteLattice`: a partial order
with a supremum for every predicate. `⊑` denotes the paper's `≤`.
There is no added finiteness, distributivity, or nonempty-family
restriction. `Context` assumes downward closure and arbitrary join closure
in both incidence coordinates; its Galois maps and closure laws are
proved. `Bond` adds exactly the two closed-generator identities. `Info`
assumes only the incidence law for two functions, with no monotonicity
assumption. Classical point carriers may be empty. Sets are predicates.

The six companion foundation modules are bundled in this project and
compiled with its own version pins. The manuscript result numbers in
[RESULTS.md](RESULTS.md) are generated from the current TeX auxiliary file.

The categorical layer uses Mathlib `Category`, `Functor`, full
subcategories, natural isomorphisms, `Equivalence`, and `Adjunction`.
Object and attribute carriers in a bundled category share a fixed Lean
universe. The underlying algebraic statements generally allow separate
universes. The terminal-object obstruction and the counterexample to
fullness are instantiated at universe zero. In particular, the former
also proves failure of Mathlib `HasTerminal` and `HasLimits`, rather than
leaving the consequence to an informal category-theoretic argument.

For Corollary 10.15, `H` and `J` have the same attribute lattice.
The hypothesis `h` identifies incidence in `H` with incidence along
the object map `e` into `J`. The numbered statement takes `e` to be the inclusion
of a complete subset with its inherited order. The extension uses only
the incidence identity and the context structures. Theorem 10.11
supplies the factorization through the image itself. The total
two-element example uses predicates on a singleton for each chain
and predicates on the empty type for the singleton restriction.

In Table 1, the lower two points and the two endpoints are the image
carriers of `Three.rBond` and `Three.qBond`. The common image construction
supplies the complete inherited orders and all three original attributes.
The tests use actual bond equations and categorical epicity. In the
full-chain case they quantify over every candidate first factor.

For an inclusion, `inclusion_image` uses `imageSet_iff` to drop the
source closedness condition and `inclusion_generators` to compute each
row. Its range formula also applies to a noninjective index map.

Corollary 10.16 allows different attribute lattices.
Its input is an arbitrary Mathlib `Mono m` with the same target as `R`.
Both `imageSet R` and `imageSet m` are subsets of that target's object
lattice. The first factor of `m` is invertible by Corollary 10.12.
Composing with this isomorphism reduces the two tests to Corollary 10.15
for the closed carrier of the image of `m`. Composition in Lean is written
in diagrammatic order, so `q ≫ m = R` means that m follows q.

The comparison after Corollary 10.16 uses the actual map of
`bondSupEquivalence`. Its domain and codomain consist of closed extents.
The lemma `sup_image` forgets the proof of closedness to express the
range as a subset of the original target lattice. The join-preservation
test in Sup uses all predicates, including the empty predicate.

The axiom audit checks every indexed named theorem and definition,
including data definitions whose fields contain proofs. Category and
functor laws enter their transitive dependencies. Only `propext`,
`Classical.choice`, and `Quot.sound` are permitted. The source scan rejects
admissions, `native_decide`, custom axioms, and unsafe declarations.
`leanchecker --fresh --verbose BondChecksSubobjects` replays the compiled
root module with Lean's own kernel. It is not a second, independently
implemented proof checker.

## Guide by mathematical construction

| Paper | Lean interpretation |
| --- | --- |
| §§3–4 | `Context` implements the two arbitrary-join axioms, and `Bond` adds closure of the two generators. `Bond.comp_F` and `Bond.comp_G` calculate the two composite generators. The finite chain example has actual bond witnesses. |
| §5 | Classical extents and intents on the underlying sets are principal ideals. Rectangle lifting and singleton recovery are inverses. The functors, natural isomorphisms and adjoint equivalences are Mathlib objects. |
| §§6–8 | Functional pairs initially have arbitrary component functions. The induced bond recovers a normalized pair with closure-valued components. Ordinary function composition gives the normalized category, with the closure pair as identity. The concept equivalence and the quotient universal property are checked separately. |
| §9 | Transposing the incidence exchanges the carriers and reverses the arrow. The dual bond test uses the transposed target, with the original carrier orders. |
| §10 | The image contains target extents in the range on closed source extents. Its lattice structure uses joins in the closed target and meets computed inside the image. Its incidence is the restriction of target incidence. The epic and monic factors are Mathlib morphisms. |
| §§6, 10–11 | [BondChecksCarrierModels.lean](BondChecksCarrierModels.lean) contains the two principal closed-fiber identities, both direct-image criteria, the two legs through the polarity of the bond, the unique comparison isomorphism with both triangles and the exact image of the three-element example. |

## Image, uniqueness and orthogonality

[BondChecksMonics.lean](BondChecksMonics.lean) tests cancellation against
a two-element context. [BondChecksBalanced.lean](BondChecksBalanced.lean)
turns the kernel criteria into identities of closures and constructs an
actual inverse to a bimorphism. [BondChecksSubcontexts.lean](BondChecksSubcontexts.lean)
treats restrictions, including the nullary joins and meets.
[BondChecksImage.lean](BondChecksImage.lean) retains the original
attribute carrier when restricting the image. The point witness in
`Image` belongs to the full source extent lattice.

[BondChecksUniqueness.lean](BondChecksUniqueness.lean) identifies the
image carriers of alternative factorizations and constructs the unique
commuting isomorphism. [BondChecksFactorization.lean](BondChecksFactorization.lean)
proves uniqueness even among all bonds satisfying the first triangle.
Its `diagonal_unique` states existence and uniqueness for every epic/monic
square. The Mathlib weak factorization system instance packages existence;
the separate uniqueness theorem supplies orthogonality.

In the paragraph after Theorem 10.13, the two middle contexts share the
attribute carrier. In [BondChecksCarrierModels.lean](BondChecksCarrierModels.lean)
the definitions `toPolarity` and `toImage` specify the relations in (10.2).
The four equalities in `comparison_equations` are equalities of typed bonds.
In particular, they do not require a bijection of the two object carriers.
See the supplementary claims in [RESULTS.md](RESULTS.md) for the links.

## Reading the evidence

The source scan and kernel replay apply to the formal declarations under
the pinned toolchain. The manuscript map documents their interpretation.
Hash and label checks identify the text audited and detect missing units;
the correspondence between a Lean proposition and its printed statement
requires mathematical reading. See [README.md](README.md) for reproduction.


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
