# Manuscript-to-Lean correspondence

This is the manually reviewed correspondence for the current manuscript
(`characterizations.aux`, numbering checked on 2026-12-17). The formal declarations
are indexed with file/line references and exact hashes in
[formalization-checks.json](formalization-checks.json).

The source comments and this guide follow the Section 5 numbering of
the manuscript accompanying `characterizations-v1.4`. Corollary 5.1 is
the closure-system criterion. Examples 5.2, 5.3 and 5.4 treat Pareto
frontiers, a relational image and the mixed open/closed context,
respectively. The linear span and order cases are in the prose of §5.1.

The checker validates the Lean statements. The correspondence table is a
human mathematical assessment, not a machine-checked translation of the
LaTeX source. No percentage of the paper is claimed.

The targeted literature-comparison additions are also formalized:

- `Independence.lean` constructs literal two- and three-element complete
  chains, computes their residuals and proves the three separate failures.
  `theta_conditions_iff` connects these closure formulas to the three
  conditions on the existing lattice-theoretic closure-system contexts.
- `PatternProjections.lean` proves completeness of the kernel fixed-point
  carrier, the projected-meet formula (including the empty case), the
  pattern Galois ideal, and the identity/inclusion infomorphism. The
  projected-description meet is checked through its lower-bound property.
  No ambient-meet preservation or finiteness assumption is used.

The table follows the current manuscript numbering. Supplementary span
calculations and the alternative nonfaithfulness witness are also retained.
The two-pass finite test in Section 6 uses the table-lookup model stated
in the paper.

| Manuscript material | Formal counterpart | Scope |
| --- | --- | --- |
| Galois-ideal definition, (3.3), Galois identities, (3.5) | `Context`, `incidence_iff_le_F`, `incidence_iff_le_G`, `FGF`, `GFG`, `c_closure`, `d_closure`, `close_left`, `close_right` | Derived from arbitrary-join-closed lower fibers, not assumed as extra axioms. |
| Concept order (3.6) | `CharacterizationsChecks.Context.concept_order` | Extent order is reverse intent order. |
| Definition 3.1, (3.8) | `CharacterizationsChecks.IsInfomorphism` | The backward function reverses direction between the attribute carriers. Neither component is required to be monotone. |
| Proposition 3.2 | `infomorphism_continuous`, `infomorphism_attribute_continuous` | Both components, no monotonicity assumption. |
| Proposition 3.3 | `residual_G`, `residual_F` | Both residual identities. |
| Theorem 3.4 | `CompletionConditions`, `object_completion_iff`, `completion_sufficient` | Exactly the three conditions and the specified canonical companion. |
| Example 3.5 | `Independence.lean` | The three chain counterexamples and their context realizations. |
| Corollary 3.6 | `PrincipalCriterion`, `principal_completion_iff`, `residual_principal` | Closed principal generators; their residual formula. |
| Corollary 3.7 | `normalized_join_completion_iff`, `normalized_adjunction`, `normalized_right_closed` | Joins in the actual closed target lattice, including its empty join. Domain is the full source lattice. |
| Proposition 3.8 | `SetClosureContinuous`, `set_continuity_completion_iff` | All subsets, including the empty set. The continuity condition uses the stated principal closures as elementwise inequalities; the actual ordinary double derivations and both principal-ideal formulas are checked in `UnderlyingExtents.lean`. |
| Theorem 3.9 | `attribute_completion_iff`, `transpose_infomorphism` | Actual transpose and reversal, not an informal appeal to duality. |
| Lemma 3.10 | `normalized_invariant` and its transpose | Both identities on all ambient inputs. |
| Proposition 3.11 and the following companion classification | `companion_eq_normalization`, `normalize_companion`, `companions_iff_same_normalization` and their transposes | Normalization and uniqueness of the normalized representative. |
| Example 3.12 | `Five` namespace in `Examples.lean` | Five-element complete lattice, context, residual table, nonclosed p, nonempty inverse fiber, failure of the global counit, failure of monotonicity/join preservation, and three distinct companions with the same normalization. The two-attribute carrier is represented as reverse-ordered `{a,top}`, corresponding to the manuscript's `{0,1}`. |
| Proposition 3.13 | `companion_mono` and its transpose | The formula is monotone for any input function. |
| Proposition 3.14(i–ii) | `join_completion_iff`, `attribute_join_completion_iff`, `join_completion`, `attribute_join_completion` | Arbitrary joins, canonical formulas, monotone companions. |
| Corollary 3.15(i–ii) | `identity_object_completion`, `identity_attribute_completion` | Both identity-component cases. |
| Theorem 3.16 | `concept_adjunction` | Via the explicitly proved inverse correspondence `toConcept`/`toExtent`; concept order is proved separately. |
| Corollary 3.17 | `concept_adjoint_properties`, `concept_right_preservesMeets` | Both monotonicity assertions, arbitrary joins and meets. |
| Proposition 3.18 | `concept_incidence`, `Hom.map` | Closed extents and intents are separate typed carriers. |
| Example 3.19 | `AdditionIncidences.order_no_companion`, `residual_one`, `zero_face_iff`, `minimum_no_companion`, `companionEquiv`, `companion_count`, `unique_normalized_companion`, `closed_extents`, `induced_extent` | Both incidences on the same finite lattices, exact count of 256, canonical representative, and induced extent action; `maximum_preserves_joins` and `maximum_same_companions` check the comparison with coordinate maximum. |
| Construction before Example 3.20 | `CharacterizationsChecks.Diamond.source`, `CharacterizationsChecks.Diamond.target`, `CharacterizationsChecks.Diamond.companion_iff_section`, `CharacterizationsChecks.Diamond.identity_joins` | The common object carrier is the order dual of the codomain. For an arbitrary join map, companions of the identity are exactly its sections. The cited characterization of projectivity is background. |
| Example 3.20 (`characterizations:ex:diamond-companions`) | `CharacterizationsChecks.Diamond.multiple`, `CharacterizationsChecks.Diamond.hull`, `CharacterizationsChecks.Diamond.hull_laws`, `CharacterizationsChecks.Diamond.project`, `CharacterizationsChecks.Diamond.project_joins`, `CharacterizationsChecks.Diamond.inclusion_companion`, `CharacterizationsChecks.Diamond.atom`, `CharacterizationsChecks.Diamond.whole`, `CharacterizationsChecks.Diamond.closed_shape` | The five-element lattice consists of the empty set, singletons and the full set on three points. The projection preserves arbitrary joins into the fixed points. |
| Example 3.20, fibers and count | `CharacterizationsChecks.Diamond.forced`, `CharacterizationsChecks.Diamond.top_fiber`, `CharacterizationsChecks.Diamond.section_with_top`, `CharacterizationsChecks.Diamond.companionEquiv`, `CharacterizationsChecks.Diamond.companion_count` | Every proper closed set has a unique lift. A bijection with Boolean subsets containing at least two points counts all four companions. |
| Example 3.20, obstruction | `CharacterizationsChecks.Diamond.pair_join`, `CharacterizationsChecks.Diamond.fixes_atom`, `CharacterizationsChecks.Diamond.no_binary`, `CharacterizationsChecks.Diamond.no_join_companion` | Two pairs force incompatible binary joins. No companion preserves arbitrary joins. |
| Section 4.1, category construction | `Hom.id`, `Hom.comp`, `id_comp`, `comp_id`, `assoc` | Actual typed morphism laws. The original relation-only smoke tests remain as well. |
| Section 4.1, identity preservation and composition; Theorem 4.1 | `Hom.map_id`, `Hom.map_comp`, `Context.concept` | The functor laws and Galois-ideal structure on concept contexts. |
| Example 4.2 | `concept_functor_not_faithful`; `MathlibCategory.conceptFunctor_not_faithful` | The printed witness on the three-element chain is checked by `ThreeChain.incidence`, `closure_table`, and `distinct_arrows_same_closed_action`. The alternative witness also excludes the bundled functor’s `Faithful` instance. |
| Proposition 4.3 | `Hom.lift`, `Hom.map_lift` | Every concept-context morphism has the stated lift. |
| Example 4.4 | `TotalObstruction` namespace; `MathlibCategory.inclusion_no_left_adjoint`, `inclusion_no_right_adjoint` | Hom-set obstructions and actual nonexistence of bundled Mathlib adjunctions. The two-element carrier is represented by the powerset of `Unit`. |
| Proposition 4.5 | `Hom.one_sided_reflection`, `Hom.one_sided_coreflection`; `MathlibCategory.rightAdjunction`, `leftAdjunction` | Universal properties and actual Mathlib adjunctions, including natural transformations and both triangle fields. |
| Proposition 4.6 | `Hom.equivalent_iff_map_eq`, `Hom.equivalent_comp`, `kernelSetoid` | Ambient-input kernel equivalence and composition congruence. `kernel_components_iff` proves that either closed component determines the other. |
| Theorem 4.7 (full faithfulness) | `Hom.quotient_hom_bijection` | Actual quotient types and inverse maps on each hom-set. |
| Theorem 4.7 | Core quotient laws; `MathlibCategory.quotientEquivalence`, `quotientAdjunction`, `quotientUnit`, `quotientCounit` | Actual Mathlib categories, functors, natural isomorphisms, equivalence and adjunction. The counit evaluates closed representatives, implementing the manuscript's identification with the original closed carrier. |
| After Theorem 4.7 | `closeArrow_equivalent`, `closed_representative_unique`, `concept_completion_unique` | Each kernel class has a unique closed representative. On concept carriers an object map admits a unique companion exactly when it preserves all joins. `MathlibCategory.supLatticeEquivalence` gives the bundled equivalence with complete lattices and join-preserving maps. |
| Proposition 4.8 | Core powerset laws; `MathlibCategory.powersetFunctor` and its `Faithful` instance | Ordinary classifications and lattice-theoretic contexts are separate bundled categories. |
| Example 4.9 | `nonPointPowersetHom`, `discrete_not_from_point_map`; `MathlibCategory.powersetFunctor_not_full` | The specified total-incidence witness and non-fullness of the bundled powerset functor. |
| Proposition 4.10 | Core hom-set correspondence; `MathlibCategory.binaryChuFunctor`, `binaryChuFullyFaithful`, `characteristic_eq_iff` | Literal Bool-valued binary Chu spaces and actual full/faithful functor structures. The characteristic-function/incidence equivalence is now proved explicitly. |
| §5.1, closed attributes | `ClosureSpace.theta`, `theta_F`, `theta_G`, `theta_c`, `theta_d` | Attribute reverse order is explicit, including its complete lattice structure. |
| Corollary 5.1 | `theta_completion`, `continuous_iff_right_closed`, `theta_companion_unique`, `residualAttribute` | Completion, residual closedness, formula and uniqueness. |
| §5.1, adjunction on closed elements | `theta_concept_diagonal`, `closed_elements_adjunction` | Diagonal concepts and actual adjunction between fixed-point carriers. |
| §5.1, identity closures and §3.2, constant-top obstruction | `order_context_iff`, `constantTop_continuous`, `constantTop_not_completable` | Order-context characterization and insufficiency of raw closure continuity. |
| §5.1, closure refinement | `ClosureSpace.refinementHom` | Identity/inclusion infomorphism; closedness of the included attribute is proved. |
| Example 5.2 | `Pareto.down_frontier`, `frontier_infomorphism`, `frontier_closed_action`, `frontier_not_monotone` | Arbitrary finite posets, including the empty subset. A strict comparison witnesses failure of monotonicity. `frontierImage_eq_iff`, `frontierImage_completion_iff`, `frontierImage_companion_value`, and `frontierImage_unique_companion_iff` prove both equivalences and identify the unique companion for arbitrary point maps. |
| §5.1, linear span | `MathlibAlgebra.spanClosure`, `image_span`, `linearHom`, `attributesEquiv`, `attributes_order`, `submodule_adjunction`, `linear_left_submodule`, `linear_right_submodule`, `span_empty`, `projection_zero_preimage`, `projection_kernel` | Actual Mathlib vector spaces over an arbitrary field, full powerset span closure, reverse-ordered submodules, image/preimage maps, exact span transport, and the projection/kernel computation. No finite-dimensional assumption is added. |
| Section 5.2, topological specialization | Core closure-space results; `MathlibTopology.topologicalClosure`, `closedAttributesEquiv`, `closed_attributes_order`, `topological_continuity_iff`, `completable_iff_continuous`, `topologicalHom`, `topological_companion_unique`, `topological_concept_diagonal`, `closed_set_adjunction`, `topologicalFunctor` | Actual `TopologicalSpace`, `Continuous`, and `IsClosed` definitions; a bundled faithful functor from `TopCat`; the closed-set adjunction. The equivalence uses Mathlib’s continuity theorem. `discrete_indiscrete_closed_image` checks the identity example on the two-point space. |
| Section 5.2, relational direct image | `MathlibTopology.rel_companion_value`, `relImage_admits_companion_iff`, `relImage_completion_iff` | Existence, uniqueness and the universal inverse formula for arbitrary relations, using the open-hit definition of lower semicontinuity. |
| Example 5.3 | Core discrete witness; `MathlibTopology.topologicalFunctor_not_full` | Non-fullness of the actual `TopCat` functor, using the discrete one-point/two-point example. |
| Example 5.4 (Corollary 3.7 applied to two topologies) | `Bitopology.incidence`, `mixed_F`, `mixed_G`, `mixed_c`, `mixed_factorization_iff` | Two arbitrary topologies on each carrier. The inverse attribute order, interior of closure, and existence and uniqueness of the join-preserving factor are explicit. `Bitopology.representedMacNeilleIso` constructs the isomorphism with MacNeille cuts from the two mixed bases and the given representation of the lattice. `representedMacNeilleIso_principal` verifies the canonical embedding. Existence of the pairwise Stone representation is the cited duality input. |
| Example 5.4, Cantor space | `CantorTransposition.puncture_dense`, `transpose_not_monotone`, `transpose_infomorphism`, `normalized_transpose`, `regular_open_action` | For every point of the product of countably many discrete two-point spaces, its complement is a proper dense open. The function exchanges this open with the whole space and fixes every other open. The identity attribute function is a companion and the induced regular-open action is the identity. |
| Example 5.4, Jibladze bispaces | `Bitopology.IsBispace`, `bispace_extent_id`, `bispace_intent_id`, `bispace_completion_iff`, `opens_sup_val` | The hypothesis equates the first opens with the second closed sets on each space. A function between the first-open lattices admits a companion exactly when it preserves arbitrary joins, which are unions including the empty union. |
| Pointfree paragraph after Example 5.4 | `Biframe.Presentation`, `incidence`, `le_relativePseudo_iff`, `context_F`, `context_G`, `context_c`, `factorization_iff` | Disjointness is computed in the total frame. The two injectively embedded components generate it; the largest disjoint elements give the Galois maps. The unique-factor criterion applies to an arbitrary function between first components. |
| Spatial interpretation of biframe incidence | `SpatialBiframe.generated`, `presentation`, `mixed_incidence`; `Bitopology.openAttrEquiv`, `complement_order_iff` | The ambient topology is generated by the two given topologies. Complement identifies second opens with reverse-ordered closed attributes; under this bijection the concrete biframe incidence and the mixed topological incidence agree. |
| Section 6 | `FiniteCompletion.scan_eq_residual`, `checkColumn_success_iff`, `mismatch_certifies`, `nonclosed_certifies`, `empty_column_rejected`, `table_passes_iff`, `stored_companion`, `rowVisits_bound`, `table_size` | The two-pass scan produces the normalized companion or a failure witness. The row-visit bound and number of stored results are checked in the supplied-table model; runtime constants and actual memory use are implementation dependent. |
| Literature comparisons, bibliography, novelty assertions | Not formalized | Literature attribution and historical novelty are not proof-kernel questions. |

## December 7 additions

| Passage | Lean declarations | Correspondence |
| --- | --- | --- |
| §2, Booleanization | `Booleanization.closure_eq`, `regular_factorization_iff`, `frameFactor_iff`, `weakly_open_iff_frameFactor` | Frame disjointness induces double pseudocomplementation. For an arbitrary function with a companion, the commuting factor preserves joins. Requiring it also to preserve top and binary meets gives the corresponding laws after regularization. For a frame homomorphism the square exists precisely under the weak-openness inequality of Banaschewski and Pultr §1.1. |
| §2, nonemptiness test | `Booleanization.test_values`, `test_joins`, `test_infomorphism`, `boolean_closure`, `test_regular_action`, `test_has_no_frameFactor` | The powerset of Bool maps to the powerset of a singleton, a two-element Boolean frame. Direct image tests nonemptiness. Its companion is preimage. The disjoint singletons witness failure of meet preservation. |
| §5.2, d-frames | `DFrameConsistency.Presentation`, `column_join`, `row_join`, `polar_bounds`, `extent_closure`, `factorization_iff` | The full presentation includes both predicates and balance. Each consistency fiber contains bottom, is directed and contains its supremum. This gives the context without using totality. Its closure composes the two largest-consistent-element maps. |
| §5.2, Cantor cover | `CantorTransposition.transpose_consistency`, `transpose_fails_totality` | Complement identifies the second opens with the closed attributes. The transposition preserves disjointness for all inputs, whereas the whole and the empty open cease to cover after transposition. |

## Representation and trust boundaries

- `⊑` is the manuscript's lattice order. It is unrelated to a finiteness
  restriction. Predicates represent arbitrary subsets.
- The `Context` structure contains exactly downward closure in both
  coordinates and arbitrary-join closure of both fibers. Its derived
  `F`, `G`, `c`, and `d` are definitions followed by proofs.
- `PreservesJoins` includes the empty subset. Closed target joins use
  the constructed complete lattice of fixed points, not ambient joins.
- The canonical companion, residual, and normalized adjoint theorems
  do not assume that the prescribed function is monotone. Separate
  join-preserving cases add that explicit hypothesis.
- The independent core expresses categorical laws directly. The Mathlib
  interface now bundles categories, functors, the quotient adjoint
  equivalence, and both one-sided adjunctions. The bundled categories use
  a common carrier universe, as usual for small categories; the core
  order-theoretic results retain independent carrier universes.
- The formalization can validate the mathematical statements while
  using different proof steps from the printed proof. It does not certify
  each English sentence or the historical provenance of a result.
- Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) are
  permitted. All theorem dependencies are listed in the generated audit;
  no additional mathematical axiom or incomplete proof is permitted.

Some two-element carriers are represented by
isomorphic powersets or fixed-point carriers as noted above. These
representation choices do not replace the manuscript's lattice-theoretic
hypotheses by classical-context hypotheses. English exposition,
literature attribution, and historical novelty remain outside proof-kernel
validation. The source-to-formal-statement correspondence remains a
mathematical review obligation rather than an automated PDF translation.
