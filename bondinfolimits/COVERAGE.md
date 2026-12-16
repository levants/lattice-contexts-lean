# Scope of the Lean verification

All **50 active formal statements** have `checked` entries in
`coverage-manifest.json`. The manifest is checked against the active
LaTeX input tree and against the actual Lean declarations.

## Direct constructions

The original core constructs the coordinate and synchronized contexts,
actual bond projections and mediators, and their universal properties.
It constructs the equalizer carrier with closed ambient joins, the
restricted incidence, its column comparison, the monic inclusion, and
the unique lift. It never assumes closure under ambient meets. Both
canonical comparison bonds and their inverse equations are checked.

For arbitrary-function infomorphisms, the incidence law is separate from
join preservation. Both functional mediator constructions, empty joins,
factorization, uniqueness, induced bonds, and quotient hom-set transfer
are checked. Canonical product object components agree exactly; attribute
components agree after normalization. The compressed two-line display is
checked by `canonical_product_attr`.

The three-point powerset example proves arbitrary-join preservation,
equalization of the two chosen subsets, failure of ambient intersection
to equalize, and emptiness of every equalizing common lower bound.

## Completed categorical statements

`LimitsChecks/Categorical.lean` imports the companion's already proved
Mathlib categories, quotient equivalence, transpose self-duality, and
bond/sup-lattice equivalence. These local source copies have provenance
hashes; no sibling source is imported by path or modified.

- `productIsLimit` and `equalizerIsLimit` package this paper's actual
  coordinate product and restricted equalizer as Mathlib limit cones.
- `bondComplete` derives `HasLimitsOfSize.{u,u}` from those constructions.
- `bondCocomplete` derives `HasColimitsOfSize.{u,u}` through transpose
  self-duality and the opposite-category limit/colimit theorem.
- `quotientComplete` and `quotientCocomplete` transport both instances
  along the proved quotient/bond equivalence.
- `supEquivalence` is a bundled Mathlib equivalence, including units,
  counits, and essential surjectivity. `supEquivalence_map` identifies its
  map with the exact formula `G_J Phi_R` used in the paper.

`LimitsChecks/ConceptsAndZero.lean` completes the other two boundaries:

- `canonicalConceptEquiv` identifies actual concept pairs of the
  canonical context with the original lattice. The inherited concept
  order and complete-lattice structure are instantiated, and
  `canonicalConcept_joins` proves preservation of every join.
- `JoinContext` and `JoinArrow` form the actual category of functional
  pairs whose two components preserve arbitrary joins.
  `joinProducts` and `joinCoproducts` are Mathlib instances.
- `zeroObject` is explicitly the universal context on two one-point
  lattices. Both directions have proved unique arrows, giving
  `zeroObject_isZero` and `joinZero : HasZeroObject JoinContext`.

For the functional equalizer, `FunctionalCarriers` constructs the least
equalizing attribute above each ambient attribute. The proofs give its
adjunction to inclusion, join preservation and the unique factor through
this quotient. In `FunctionalEqualizers`, the companion residual identity
places every equalizing row generator in the attribute carrier.
`joinEqualizerIsLimit` verifies the universal property of the resulting
restricted context. Its products and equalizers yield `joinComplete`.
`FunctionalCompleteness` swaps the two components to obtain
`joinSelfDuality` and transports these limits to colimits in `joinCocomplete`.
`joinCoequalizerIsColimit` verifies the cofork obtained by transposing the
equalizer of the transposed pair.

`ProductPreservation` checks the small product and coproduct claims as
Mathlib preservation statements for the induced-bond functor. The index
type may be empty.

`EqualizerChain` constructs the parallel pair between the two finite
contexts. In `EqualizerNonpreservation`, the identity bond equalizes its
image but cannot factor through the image of its functional equalizer.
The conclusion is the negation of Mathlib's `PreservesLimit` for that
parallel pair and the bundled induced-bond functor. Transposing the
pair gives the corresponding failure of `PreservesColimit`.

Universe `u` is arbitrary. The small-diagram conclusions are stated as
`HasLimitsOfSize.{u,u}` and `HasColimitsOfSize.{u,u}` for contexts with
carriers in `Type u`; they do not claim products indexed by strictly
larger universes without lifting the carrier universe.

## Unrestricted equalizers

Section 12 uses the unrestricted category `FunctionalContext`.
`MonicInjection` proves object injectivity. The proof of `object_image`
uses the image of the least object of a limiting fork as the value
of the probe at zero. Its range is exactly the agreement set.

`QuotientColumns` constructs joins over the intersection of any family
of subsets. `UnrestrictedEqualizers` applies it to the attribute classes
and `EqualizerCriterion` applies it to rows. An injection onto the
agreement set is bundled as an equivalence from an independently
ordered carrier to the agreement subtype. The `rowLaw_iff` and
`galois_iff` proofs connect the join identity to the context axioms.
The three `hasEqualizer_iff` results relate the limiting fork to all
three other conditions in Theorem 12.6. Families in the two closure
conditions are indexed by agreement points, allowing repetitions
and the empty family. The closed join is the closure of the ambient
join. The `realizedIsLimit` construction applies to every such order.

For Proposition 12.7, `ChuEqualizer` proves the equivalence with the full
subcategory of spaces with intersection-closed rows and columns. The fork
`chuFork` is limiting against all Chu spaces. Theorems `exists_iff` and
`preserves` compare this limit with the internal universal property.

## Intermediate subcategories and separated targets

The new results use the namespace `LimitsChecks.Boundary`. The status
of each label and the full declaration names are in `coverage-manifest.json`.

- In Section 13, `ClassOf` selects actual arrows of `FunctionalContext`.
  `Intermediate` includes all two-sided join maps and composition, so
  identities are automatic. `AllEq` and `AllCoeq` spell out the internal
  universal properties, including membership of mediators and uniqueness
  among admitted maps. `allObj` uses the unrestricted limiting fork with
  inherited joins. `greatest` tests the family indexed by the whole
  source and evaluates at arbitrary subsets. This is the predicate form
  of the family proof. `dualEq` transports both factorizations, and
  `rigidity` identifies the intersection. `strictSides` uses truth values
  for the two-element lattice.
- Sections 9 and 10 use `attrProduct` and `objCoproduct` for the two
  one-sided universal properties. The same formulas in the two-sided
  category retain their original proofs. Section 11 uses the coequalizer
  in complete sup-lattices, including `attributeFactor_joins` and
  `attributeFactor_unique`. Section 13 instead uses a quotient of sets.
- For Theorem 13.3, `pointTest`, `ontoFree` and `joinsOfTests` are shared
  by the equalizer and coproduct arguments. `bottomTest` uses the empty
  copower. `coproductTest` works for an arbitrary internal coproduct of
  copies of the canonical context of a singleton powerset. It requires
  agreement after the point tests, with no assumption on the vertex.
  `greatestCoproduct` and `greatestProduct` prove the two bounds.
- For Corollary 13.4, `Wide d` bundles the original contexts with hom
  subtypes. The four constructions from Mathlib's universal properties
  give the predicates used by the maximality tests. `ofComplete` and
  `ofCocomplete` assume respectively `HasLimitsOfSize.{u,u}` and
  `HasColimitsOfSize.{u,u}`. Each proves equality of the arrow classes
  pointwise. The positive direction uses the existing instances for
  `JoinContext`.
- Proposition 13.5 uses concrete small contexts in universe zero.
  `noInitial` uses a total two-chain target. `noBinary` changes only
  the value at the full Boolean square, and `noPowers` transposes the
  obstructions. These tests rule out arbitrary competing constructions.
- `existsIff` and `joinsIff` use the powerset of a lifted Boolean type
  as the four-element square. `proper` computes the exact agreement set.
  `fullSubcategory` supplies an ambient Mathlib limiting fork with a
  separated vertex for separated endpoints. All morphisms and lifts
  between such objects are admitted by definition of a full subcategory.
- In Section 15.1, `attrFanLimit` and `objCofanColimit` give the chosen
  coordinate cones in the bundled categories. For every small family,
  `preserveAttr` proves `PreservesLimit` and `preserveObj` proves
  `PreservesColimit` for the corresponding functor `inducedOn`.
- In Section 15.3, `preservationIff` uses Mathlib's `PreservesLimit`. The
  positive direction restricts the canonical representative of the bond,
  then recovers the factor by testing its attributes. The negative test
  uses the canonical context on a singleton powerset. Its opposite
  attribute chain gives the same incidence as the two-point test.
  `emptyDifference` checks the discrepancy before normalization.
- In Section 15.4, `normalizedJoin`, `rangeSubsets` and `canonicalTest`
  test both images in their ambient orders.

## Trust and interpretation


Lean and Mathlib are pinned to 4.37.0, with all transitive dependency
revisions recorded in `lake-manifest.json`. The audit prints axiom
dependencies for every new named declaration, including named instances,
and every declaration named in the coverage manifest. Only `propext`,
`Classical.choice`, and `Quot.sound` are allowed. No admitted proof,
project-specific axiom, native-decision shortcut, or unsafe proof code is
used in the project sources.

Coverage is a checked correspondence between manuscript statements and
Lean declarations, not a machine-verified translation of English or
LaTeX. All numbered formal results are now covered. This does not certify
bibliographic metadata or every explanatory sentence as a separate Lean
theorem. `formalization-checks.json` and the local build, axiom, and kernel
logs contain the reproducible verification evidence.
