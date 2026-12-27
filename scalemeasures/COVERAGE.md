# Correspondence with the manuscript

The tables use stable LaTeX labels. Several declarations may supply parts
of one result. Equations sharing a proof are grouped. See also the maps for
[concepts and quotients](ScaleChecks/Comparison.md), [classical contexts
and topology](ScaleChecks/Classical.md) and [products and coproducts](ScaleChecks/Products.md).
The JSON manifest is the union of all four tables.

Version 1.2 uses the object completion criterion in Theorem 4.2.
Corollary 4.3 treats the two components together. Section 7 factors
the induced bond through the object map. See [Reductions](ScaleChecks/Reductions.lean)
for the tests and changes of domain used in these arguments and in Section 8.
References to the first companion follow [arXiv:2612.29165v1](https://arxiv.org/html/2612.29165v1).
In that edition Corollary 3.6 is the principal ideal criterion and
Corollary 3.7 is the normalized join criterion. Some comments in the
pinned background sources use earlier numbering.

| Manuscript locator | Checked declarations |
| --- | --- |
| `eq:derivations`, `eq:incidence` | `CharacterizationsChecks.Context`, `CharacterizationsChecks.Context.F`, `CharacterizationsChecks.Context.G`, `CharacterizationsChecks.Context.incidence_iff_le_F`, `CharacterizationsChecks.Context.incidence_iff_le_G`, `CharacterizationsChecks.Context.FGF`, `CharacterizationsChecks.Context.GFG` |
| `eq:extents` and the fixed-point order | `CharacterizationsChecks.Context.c_closure`, `CharacterizationsChecks.closedCompleteLattice`, `LimitsChecks.closed_iInf`, `CharacterizationsChecks.Context.concept_order` |
| `eq:residual-candidate`, `eq:residual-unit` and global adjunctions | `CharacterizationsChecks.residual`, `CharacterizationsChecks.residual_mono`, `CharacterizationsChecks.le_residual`, `CharacterizationsChecks.preservesJoins_adjunction`, `CharacterizationsChecks.adjunction_preservesJoins`, `ScaleChecks.Comparison.Examples.failed_test` |
| `eq:infomorphism`, `eq:infomorphism-fiber` | `CharacterizationsChecks.IsInfomorphism`, `CharacterizationsChecks.isInfomorphism_iff_le`, `CharacterizationsChecks.residual_G` |
| `characterizations:def:scale-measure`, `eq:closed-adjunction`, underlying ordinary contexts | `ScaleChecks.Scale`, `ScaleChecks.Scale.principal`, `ScaleChecks.scale_of_principal`, `ScaleChecks.underlying_extent`, `ScaleChecks.underlying` |
| `characterizations:thm:scale-measure-characterization`, column test | `ScaleChecks.three`, `ScaleChecks.column_counit_iff`, `CharacterizationsChecks.completion_necessary`, `CharacterizationsChecks.infomorphism_continuous`, `CharacterizationsChecks.normalized_mono`, `CharacterizationsChecks.object_completion_iff` |
| `eq:transposed-derivations`, `eq:transposed-extents`, `eq:transposed-infomorphism` | `CharacterizationsChecks.Context.transpose`, `CharacterizationsChecks.transpose_infomorphism`, `CharacterizationsChecks.residual_F` |
| `cor:infomorphism-transposed-scale-measure`, `eq:infomorphism-extent-adjunction`, `eq:infomorphism-intent-adjunction` and both counits | `ScaleChecks.both`, `ScaleChecks.component_counits`, `ScaleChecks.scale_iff_info` |
| `prop:scale-measure-companion`, `eq:canonical-scale-companion` | `ScaleChecks.canonical`, `ScaleChecks.scale_iff_info`, `CharacterizationsChecks.companion_eq_normalization` |
| `cor:identity-scale-measure`, `eq:identity-scale-closure` | `ScaleChecks.identity_test`, `CharacterizationsChecks.identity_object_completion` |
| Composition proof, `eq:composed-closed-equivalence`, `eq:composed-residual-closedness` | `ScaleChecks.chain` |
| Composition proof, `eq:composite-residual-identity`, `eq:composite-residual-equivalence` | `ScaleChecks.chain_residual`, `ScaleChecks.chain` |
| `cat:thm:composition-of-scale-measures`, `cat:prop:identity-mapping`, `eq:extent-preserving-scale-measure` | `ScaleChecks.Scale.comp`, `ScaleChecks.scale_id`, `ScaleChecks.restrict_comp` |
| `lem:scale-closed-factorization`, `eq:scale-closed-factorization` | `ScaleChecks.normalized_scale_iff`, `CharacterizationsChecks.normalized_join_completion_iff`, `ScaleChecks.closure_onto_extents`, `ScaleChecks.factorization`, `ScaleChecks.Scale.norm` |
| `lem:scale-fiber-realization`, `eq:scale-fiber-context` and independence of fiber orders | `LimitsChecks.QuotientColumns.fiberLattice`, `LimitsChecks.QuotientColumns.classJoin_spec`, `ScaleChecks.fiberOrder`, `ScaleChecks.project_joins`, `ScaleChecks.realized_incidence`, `ScaleChecks.realized_c`, `ScaleChecks.project_top`, `ScaleChecks.realized_extents`, `ScaleChecks.change_order` |
| `thm:scale-equalizers`, `eq:scale-equalizer-sets`, `eq:scale-equalizer-realization` | `ScaleChecks.IsEq`, `ScaleChecks.HasEq`, `ScaleChecks.Condition`, `ScaleChecks.eq_same`, `ScaleChecks.probe`, `ScaleChecks.eq_onto`, `ScaleChecks.eq_necessary`, `ScaleChecks.ep_onto`, `ScaleChecks.eq_realized`, `ScaleChecks.equalizer_iff` |
| `cor:scale-restricted-equalizer`, `eq:scale-restricted-equalizer`, `eq:scale-restricted-derivations` and strictness | `ScaleChecks.sub_joins`, `ScaleChecks.cut_formulas`, `ScaleChecks.restricted_equalizer`, `ScaleChecks.ambient_of_maps`, `ScaleChecks.ambient_not_necessary` |
| `ex:scale-equalizer-obstructions` | `ScaleChecks.Finite.no_agreement`, `ScaleChecks.Finite.common_bond`, `ScaleChecks.Finite.nonempty_failure`, `ScaleChecks.Finite.bottom_case`, `ScaleChecks.Finite.failure_of_preservation`, `BondChecks.Bond.id_comp` |
| `eq:scale-coequalizer-extents` | `ScaleChecks.stable_residual`, `ScaleChecks.stable_meet`, `ScaleChecks.reflector`, `ScaleChecks.reflect_test`, `ScaleChecks.reflect_fixed`, `ScaleChecks.extent_quotient`, `ScaleChecks.sup_coequalizer` |
| `thm:scale-coequalizers`, `eq:scale-coequalizer-fibers`, `eq:scale-coequalizer` | `ScaleChecks.Gen`, `ScaleChecks.project`, `ScaleChecks.reflect_pair`, `ScaleChecks.reflect_close`, `ScaleChecks.label`, `ScaleChecks.label_onto`, `ScaleChecks.IsCoeq`, `ScaleChecks.mediator_closed_values`, `ScaleChecks.coequalizer`, `ScaleChecks.quotient_preserved` |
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
