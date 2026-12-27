# Concept maps and the two successive quotients

`ScaleChecks/Comparison.lean` uses exact object functions with a proof
of the two scale conditions. Its two quotients are constructed on each
hom-set with explicit induced composition, identity classes and inverse
bijections. The functors on the original and concept contexts use
Mathlib categories. The bundled categories fix one common universe for
the carriers. The formulas on individual arrows permit different
universes for the lattices.

| Manuscript locator | Checked declarations |
| --- | --- |
| `cor:identity-scale-measure`, reconstruction on extents | `ScaleChecks.identity_test`, `ScaleChecks.Comparison.identity_extent`, `ScaleChecks.Comparison.reconstruction`, `ScaleChecks.mutual_id` |
| `ex:no-companion`, contexts and residual | `ScaleChecks.Comparison.Examples.two_values`, `ScaleChecks.Comparison.Examples.total_derivations`, `ScaleChecks.Comparison.Examples.axes_incidence`, `ScaleChecks.Comparison.Examples.axes_derivations`, `ScaleChecks.Comparison.Examples.axes_c`, `ScaleChecks.Comparison.Examples.residual_reversal` |
| `ex:no-companion`, failure of the weakened definition | `ScaleChecks.Comparison.Examples.Weak`, `ScaleChecks.Comparison.Examples.weak_reversal`, `ScaleChecks.Comparison.Examples.failed_test`, `ScaleChecks.Comparison.Examples.no_companion`, `ScaleChecks.Comparison.Examples.weak_composition` |
| `ex:nonmonotone-scale-measure` | `ScaleChecks.Comparison.Examples.nonmonotone`, `ScaleChecks.Comparison.Examples.empty_join_fails`, `ScaleChecks.Comparison.Examples.restriction_fails` |
| `cat:thm:category-of-extent-preserving-scale-measures` | `ScaleChecks.Comparison.Bundled.ExactContext`, `ScaleChecks.Comparison.one`, `ScaleChecks.Comparison.compose` |
| `eq:extent-adjunction-maps`, `eq:extent-adjunction` | `ScaleChecks.Comparison.restrictScale`, `ScaleChecks.Comparison.right`, `ScaleChecks.Comparison.extent_adjunction`, `ScaleChecks.Comparison.extent_properties` |
| `eq:normalized-source-invariance`, `eq:normalized-composition`, inserted closure | `ScaleChecks.Scale.norm`, `CharacterizationsChecks.normalized_adjunction`, `ScaleChecks.Comparison.onConcept_comp`, `ScaleChecks.Comparison.Bundled.inserted_closure` |
| `eq:scale-concept-context` | `CharacterizationsChecks.Context.concept_incidence_iff`, `CharacterizationsChecks.Context.concept_F`, `CharacterizationsChecks.Context.concept_G`, `CharacterizationsChecks.Context.concept_c`, `CharacterizationsChecks.Context.concept_d` |
| `prop:scale-concept-infomorphism`, `eq:scale-concept-components`, `eq:scale-concept-incidence` | `ScaleChecks.Comparison.onConcept`, `ScaleChecks.Comparison.concept_components`, `ScaleChecks.Comparison.onConcept_forget`, `ScaleChecks.Comparison.ambient_incidence` |
| `cor:scale-concept-adjunction`, `eq:scale-concept-pair-maps` | `ScaleChecks.Comparison.pair_formulas`, `ScaleChecks.Comparison.pair_adjunction`, `ScaleChecks.Comparison.extent_properties`, `CharacterizationsChecks.Context.toConcept_toExtent`, `CharacterizationsChecks.Context.toExtent_toConcept`, `CharacterizationsChecks.Context.concept_order` |
| `eq:scale-concept-attribute-composition` and identities | `ScaleChecks.Comparison.onConcept_comp`, `ScaleChecks.Comparison.onConcept_id` |
| `prop:context-category-comparison`, lattice forgetful functor | `ScaleChecks.Comparison.Bundled.dropAttr`, `ScaleChecks.Comparison.forget_complete`, `ScaleChecks.Comparison.Bundled.drop_not_faithful` |
| `eq:object-component-quotient` | `ScaleChecks.Comparison.object_congruence`, `ScaleChecks.Comparison.objectQuotient`, `ScaleChecks.Comparison.objectQuotient_id`, `ScaleChecks.Comparison.objectQuotient_comp` |
| `prop:concept-category-comparison`, strict inverse and equivalence with Sup | `ScaleChecks.Comparison.Bundled.drop_add`, `ScaleChecks.Comparison.Bundled.add_drop`, `ScaleChecks.Comparison.closed_iff_joins`, `ScaleChecks.Comparison.Bundled.extentEquivalence`, `ScaleChecks.Comparison.Bundled.extentEquivalence_map`, `BondChecks.Categorical.supConcept` |
| `prop:concept-category-comparison`, normalized restrictions | `ScaleChecks.Comparison.onConcept_full`, `ScaleChecks.Comparison.restrictScale_full`, `CharacterizationsChecks.Hom.map_lift`, `ScaleChecks.Comparison.Bundled.projectScale`, `ScaleChecks.Comparison.Bundled.projectInfo`, `ScaleChecks.Comparison.Bundled.projectScale_not_faithful`, `ScaleChecks.Comparison.Bundled.projectInfo_not_faithful`, `ScaleChecks.Comparison.Bundled.scaleSection`, `ScaleChecks.Comparison.Bundled.infoSection` |
| `eq:scale-bond-composition`, `eq:scale-induced-bond` | `BondChecks.Bond.comp_incidence`, `ScaleChecks.Comparison.toBond_incidence`, `ScaleChecks.Comparison.toBond_generators`, `ScaleChecks.Comparison.toBond_one`, `ScaleChecks.Comparison.toBond_comp` |
| `prop:scale-bond-quotient`, `eq:scale-bond-kernel` | `ScaleChecks.Comparison.toBond_forget`, `ScaleChecks.Comparison.toBond_full`, `ScaleChecks.Comparison.Bundled.induced_not_faithful`, `ScaleChecks.induced_iff_restriction`, `ScaleChecks.Comparison.toBond_kernel`, `ScaleChecks.Comparison.restrict_kernel`, `ScaleChecks.Comparison.closed_congruence`, `ScaleChecks.Comparison.closedQuotient`, `ScaleChecks.Comparison.closedQuotient_id`, `ScaleChecks.Comparison.closedQuotient_comp` |
| Composite and identity obstructions for the two representative choices | `ScaleChecks.Comparison.Bundled.composite`, `ScaleChecks.Comparison.complete_one`, `ScaleChecks.Comparison.representative_id`, `ScaleChecks.Comparison.Bundled.identity_obstructions` |
| `eq:scale-bond-concept-restriction`, `cor:scale-bond-concepts` | `ScaleChecks.Comparison.restrictBond_incidence`, `ScaleChecks.Comparison.restrictBond_square`, `ScaleChecks.Comparison.restrictBond_injective`, `ScaleChecks.Comparison.restrictBond_full`, `ScaleChecks.Comparison.Bundled.restrictionEquivalence`, `ScaleChecks.Comparison.Bundled.restriction_map` |
| `eq:scale-bond-concept-equivalences`, lower squares of `eq:context-category-diagram` | `ScaleChecks.Comparison.Bundled.induced_from`, `ScaleChecks.Comparison.Bundled.from_induced`, `ScaleChecks.Comparison.Bundled.info_square`, `ScaleChecks.Comparison.Bundled.bond_square` |

The two-point examples use propositions ordered by implication. False
and true are the endpoints and negation is the reversal. Concept pairs
are ordered by their extent. Preservation of joins and meets uses the
complete lattice on extents and the explicit inverse maps between
extents and concept pairs. Concept carriers are subtypes, so the two
sections of normalized restriction use natural isomorphisms. The
horizontal comparisons on closed carriers have strict inverse functors.
See [the classical comparison](Classical.md) for the upper squares,
the constant-top counterexample and the topological specialization.
