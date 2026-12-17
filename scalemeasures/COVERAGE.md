# Correspondence with the manuscript

The tables use stable LaTeX labels. Several declarations may supply parts
of one result. Equations sharing a proof are grouped. See also the maps for
[concepts and quotients](ScaleChecks/Comparison.md), [classical contexts
and topology](ScaleChecks/Classical.md) and [products and coproducts](ScaleChecks/Products.md).
The JSON manifest is the union of all four tables.

In version 1.1 the proof of Theorem 5.3 incorporates the three former
composition propositions. Equations (5.1)–(5.4) retain their labels.
The proof uses the same closed residual and the same equivalence on all
source elements. The identity comparison for two topologies is now
equation (7.12) in Section 7.4.

| Manuscript locator | Checked declarations |
| --- | --- |
| `eq:derivations`, `eq:incidence` | `CharacterizationsChecks.Context`, `CharacterizationsChecks.Context.F`, `CharacterizationsChecks.Context.G`, `CharacterizationsChecks.Context.incidence_iff_le_F`, `CharacterizationsChecks.Context.incidence_iff_le_G`, `CharacterizationsChecks.Context.FGF`, `CharacterizationsChecks.Context.GFG` |
| `eq:extents` and the fixed-point order | `CharacterizationsChecks.Context.c_closure`, `CharacterizationsChecks.closedCompleteLattice`, `LimitsChecks.closed_iInf`, `CharacterizationsChecks.Context.concept_order` |
| `eq:residual-candidate`, `eq:residual-unit` and global adjunctions | `CharacterizationsChecks.residual`, `CharacterizationsChecks.residual_mono`, `CharacterizationsChecks.le_residual`, `CharacterizationsChecks.preservesJoins_adjunction`, `CharacterizationsChecks.adjunction_preservesJoins`, `ScaleChecks.Comparison.Examples.failed_test` |
| `eq:infomorphism`, `eq:infomorphism-fiber` | `CharacterizationsChecks.IsInfomorphism`, `CharacterizationsChecks.isInfomorphism_iff_le`, `CharacterizationsChecks.residual_G` |
| `characterizations:def:scale-measure`, `eq:closed-adjunction`, underlying ordinary contexts | `ScaleChecks.Scale`, `ScaleChecks.Scale.principal`, `ScaleChecks.scale_of_principal`, `ScaleChecks.underlying_extent`, `ScaleChecks.underlying` |
| `characterizations:lem:scale-measure-closure-property`, `eq:scale-closure` | `ScaleChecks.three`, `CharacterizationsChecks.infomorphism_continuous` |
| `characterizations:lem:scale-measure-double-inclusion-property`, `eq:scale-counit` | `ScaleChecks.three` |
| `cor:description-counit`, `eq:description-counit` | `CharacterizationsChecks.completion_necessary`, `ScaleChecks.scale_iff_info` |
| `characterizations:lem:scale-measure-closure-monotonicity`, `eq:scale-monotonicity` | `ScaleChecks.three`, `CharacterizationsChecks.normalized_mono` |
| `characterizations:thm:scale-measure-characterization` | `ScaleChecks.three`, `CharacterizationsChecks.object_completion_iff` |
| `characterizations:prop:infomorphism-scale-measure`, `eq:infomorphism-extent-adjunction` | `ScaleChecks.both`, `ScaleChecks.scale_iff_info` |
| `eq:transposed-derivations`, `eq:transposed-extents`, `eq:transposed-infomorphism`, `eq:attribute-residual` | `CharacterizationsChecks.Context.transpose`, `CharacterizationsChecks.transpose_infomorphism`, `CharacterizationsChecks.residual_F` |
| `cor:infomorphism-transposed-scale-measure`, `eq:infomorphism-intent-adjunction`, `eq:infomorphism-intent-counit` | `ScaleChecks.both`, `ScaleChecks.three` |
| `prop:scale-measure-companion`, `eq:canonical-scale-companion` | `ScaleChecks.canonical`, `ScaleChecks.scale_iff_info`, `CharacterizationsChecks.companion_eq_normalization` |
| `cor:identity-scale-measure`, `eq:identity-scale-closure` | `ScaleChecks.identity_test`, `CharacterizationsChecks.identity_object_completion` |
| Composition proof, `eq:composed-closed-equivalence`, `eq:composed-residual-closedness` | `ScaleChecks.chain` |
| Composition proof, `eq:composite-residual-identity`, `eq:composite-residual-equivalence` | `ScaleChecks.chain_residual`, `ScaleChecks.chain` |
| `cat:thm:composition-of-scale-measures`, `cat:prop:identity-mapping`, `eq:extent-preserving-scale-measure` | `ScaleChecks.Scale.comp`, `ScaleChecks.scale_id`, `ScaleChecks.restrict_comp` |
| `lem:scale-closed-factorization`, `eq:scale-closed-factorization` | `ScaleChecks.factorization`, `ScaleChecks.Scale.norm` |
| `lem:scale-fiber-realization`, `eq:scale-fiber-context` and independence of fiber orders | `LimitsChecks.QuotientColumns.fiberLattice`, `LimitsChecks.QuotientColumns.classJoin_spec`, `ScaleChecks.fiberOrder`, `ScaleChecks.project_joins`, `ScaleChecks.realized_incidence`, `ScaleChecks.realized_c`, `ScaleChecks.project_top`, `ScaleChecks.realized_extents`, `ScaleChecks.change_order` |
| `thm:scale-equalizers`, `eq:scale-equalizer-sets`, `eq:scale-equalizer-realization` | `ScaleChecks.IsEq`, `ScaleChecks.HasEq`, `ScaleChecks.Condition`, `ScaleChecks.eq_same`, `ScaleChecks.probe`, `ScaleChecks.eq_onto`, `ScaleChecks.eq_necessary`, `ScaleChecks.ep_onto`, `ScaleChecks.eq_realized`, `ScaleChecks.equalizer_iff` |
| `cor:scale-restricted-equalizer`, `eq:scale-restricted-equalizer`, `eq:scale-restricted-derivations` and strictness | `ScaleChecks.sub_joins`, `ScaleChecks.cut_formulas`, `ScaleChecks.restricted_equalizer`, `ScaleChecks.ambient_of_maps`, `ScaleChecks.ambient_not_necessary` |
| `ex:scale-equalizer-obstructions` | `ScaleChecks.Finite.no_agreement`, `ScaleChecks.Finite.common_bond`, `ScaleChecks.Finite.nonempty_failure`, `ScaleChecks.Finite.bottom_case`, `ScaleChecks.Finite.failure_of_preservation`, `BondChecks.Bond.id_comp` |
| `eq:scale-coequalizer-extents` | `ScaleChecks.stable_residual`, `ScaleChecks.stable_meet`, `ScaleChecks.reflector`, `ScaleChecks.reflect_test`, `ScaleChecks.reflect_fixed`, `ScaleChecks.extent_quotient`, `ScaleChecks.sup_coequalizer` |
| `thm:scale-coequalizers`, `eq:scale-coequalizer-fibers`, `eq:scale-coequalizer` | `ScaleChecks.Gen`, `ScaleChecks.project`, `ScaleChecks.reflect_pair`, `ScaleChecks.reflect_close`, `ScaleChecks.label`, `ScaleChecks.label_onto`, `ScaleChecks.IsCoeq`, `ScaleChecks.coequalizer`, `ScaleChecks.quotient_preserved` |
| `ex:scale-coequalizer-diamond` | `ScaleChecks.Finite.axis_scale`, `ScaleChecks.Finite.two_thresholds`, `ScaleChecks.Finite.four`, `ScaleChecks.Finite.collapse`, `ScaleChecks.Finite.codes`, `ScaleChecks.Finite.code_pair`, `ScaleChecks.Finite.close_code`, `ScaleChecks.Finite.diamond_coeq`, `ScaleChecks.Finite.code_not_joins` |
| `sec:future-work`, tests on a meet-generating family | `ScaleChecks.meet_tests`, `ScaleChecks.scale_of_principal` |

## Reading the translation

The signs ⊑ and ≤ have the same role. A predicate represents a subset.
Suprema include the empty predicate. A context contains the original
incidence relation with both ideal laws. Extents are fixed points in the
inherited order. The closed value of a function is obtained by applying
target closure. The definition of Scale writes the equivalence in the
opposite reading direction. It quantifies over every source element.

The universal properties use functions and literal equality, with existence
and uniqueness quantified over arbitrary test contexts in the given universe.
The variables of HasEq and IsCoeq are underlying functions. The results
also apply to them before requiring the parallel pair to be scale measures.
For arrows the hypotheses are restored in stable_residual, sup_coequalizer
and quotient_preserved. Condition computes joins by applying source closure
to ambient joins of elements of the closure image. The type Agree retains
every agreement point. A realization uses principal upper sets in the base
ordered by reverse inclusion and a complete lattice on each fiber. This
gives the specified order. Completeness is encoded by all joins.

Quot takes the quotient by the equivalence generated by Gen. A stable
threshold is a closed element for which the two lower tests agree at every
point. The residual criterion identifies precisely these thresholds with H.
The reflection acts directly on the ambient lattice, and reflect_close
identifies this with first closing and then applying the extent quotient.
The diamond is the powerset of Bool, with its two singleton atoms. Three
is a three-element chain. Codes and representatives verify the exact set
quotient separately from its two-element lattice of extents.

The map records correspondence reviewed against the text. Kernel checking
applies to the Lean propositions. It does not certify translations from
English, external references, bibliographic priority or research questions.
