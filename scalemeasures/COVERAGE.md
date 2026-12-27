# Correspondence with the manuscript

The tables use stable LaTeX labels. Several declarations may supply parts
of one result. Equations sharing a proof are grouped. See also the maps for
[concepts and quotients](ScaleChecks/Comparison.md), [classical contexts
and topology](ScaleChecks/Classical.md) and [products and coproducts](ScaleChecks/Products.md).
The JSON manifest is the union of all four tables.

Version 1.4 checks the adjunction in Section 9 using an equivalence of
hom-sets. The inverse sends a join map g to the pair (g ∘ p, g).
Naturality is checked simultaneously in both variables. The proof
of projectionIdeals identifies closed subsets of a realization with
preimages of principal ideals. The theorem principalHull
identifies the closure on the identity projection. The bibliographic
comparison with Shen and Zhang is a reading of the two-element case.

Version 1.3 added the point-map test, recovery from reflected extents,
the exact criterion for inherited equalizers and Section 9. The diagram
proofs use surjections to complete lattices and commuting squares. They
express compatibility for each arrow directly. This also works for
graphs before imposing identity and composition laws. The indices,
objects and extent carriers can be taken in one universe. The proofs
use explicit universal properties. SmallLimits constructs the lattice of
compatible tuples. SmallColimits takes set and complete join-semilattice
colimits with their universal properties as inputs. Their general
existence is background in the paper. Chain constructs both colimits
for the finite stages using predicates on initial segments of the naturals.
BondColimits proves the universal property for bonds directly.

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
| `cor:scale-restricted-equalizer`, `eq:scale-restricted-equalizer`, `eq:scale-restricted-derivations` (ambient sufficient case and strictness) | `ScaleChecks.sub_joins`, `ScaleChecks.cut_formulas`, `ScaleChecks.restricted_equalizer`, `ScaleChecks.ambient_of_maps`, `ScaleChecks.ambient_not_necessary` |
| `ex:scale-equalizer-obstructions` | `ScaleChecks.Finite.no_agreement`, `ScaleChecks.Finite.common_bond`, `ScaleChecks.Finite.nonempty_failure`, `ScaleChecks.Finite.bottom_case`, `ScaleChecks.Finite.failure_of_preservation`, `BondChecks.Bond.id_comp` |
| `eq:scale-coequalizer-extents` | `ScaleChecks.stable_residual`, `ScaleChecks.stable_meet`, `ScaleChecks.reflector`, `ScaleChecks.reflect_test`, `ScaleChecks.reflect_fixed`, `ScaleChecks.extent_quotient`, `ScaleChecks.sup_coequalizer` |
| `thm:scale-coequalizers`, `eq:scale-coequalizer-fibers`, `eq:scale-coequalizer` | `ScaleChecks.Gen`, `ScaleChecks.project`, `ScaleChecks.reflect_pair`, `ScaleChecks.reflect_close`, `ScaleChecks.label`, `ScaleChecks.label_onto`, `ScaleChecks.IsCoeq`, `ScaleChecks.mediator_closed_values`, `ScaleChecks.coequalizer`, `ScaleChecks.quotient_preserved` |
| `ex:scale-coequalizer-diamond` | `ScaleChecks.Finite.axis_scale`, `ScaleChecks.Finite.two_thresholds`, `ScaleChecks.Finite.four`, `ScaleChecks.Finite.collapse`, `ScaleChecks.Finite.codes`, `ScaleChecks.Finite.code_pair`, `ScaleChecks.Finite.close_code`, `ScaleChecks.Finite.diamond_coeq`, `ScaleChecks.Finite.code_not_joins` |
| `prop:classical-scale-measures`, `ex:singleton-scale` | `ScaleChecks.PointMaps.direct_iff`, `ScaleChecks.PointMaps.emptyColumn`, `ScaleChecks.PointMaps.closure`, `ScaleChecks.PointMaps.extents`, `ScaleChecks.PointMaps.pick`, `ScaleChecks.PointMaps.small`, `ScaleChecks.PointMaps.full`, `ScaleChecks.PointMaps.same`, `ScaleChecks.PointMaps.scale`, `ScaleChecks.PointMaps.residual_fixed`, `ScaleChecks.PointMaps.not_direct` |
| `ex:singleton-scale`, `prop:context-category-comparison` | `ScaleChecks.Chain.determined`, `ScaleChecks.Chain.map_atom` |
| `eq:reflected-family`, `eq:reflected-kernel`, `prop:reflected-recovery` | `ScaleChecks.Reflected.family`, `ScaleChecks.Reflected.SameKernel`, `ScaleChecks.Reflected.pullback_iff`, `ScaleChecks.Reflected.family_separates`, `ScaleChecks.Reflected.compare_image`, `ScaleChecks.Reflected.threshold`, `ScaleChecks.Reflected.family_iff_kernel`, `ScaleChecks.Reflected.underlying_family`, `ScaleChecks.Reflected.scale_kernel`, `ScaleChecks.Reflected.lift`, `ScaleChecks.Reflected.image_correspondence` |
| `prop:reflected-recovery` | `ScaleChecks.Reflected.AtMostTwo`, `ScaleChecks.Reflected.two_bound`, `ScaleChecks.Reflected.step`, `ScaleChecks.Reflected.step_joins`, `ScaleChecks.Reflected.step_family`, `ScaleChecks.Reflected.step_tests`, `ScaleChecks.Reflected.target_test`, `ScaleChecks.Reflected.exact_criterion`, `ScaleChecks.Reflected.exact_targets` |
| `prop:reflected-recovery` | `ScaleChecks.Reflected.Automorphism`, `ScaleChecks.Reflected.image_automorphism`, `ScaleChecks.Reflected.rigid_iff`, `ScaleChecks.Reflected.exact_rigid`, `ScaleChecks.Reflected.three_tests` |
| `cor:scale-restricted-equalizer` | `ScaleChecks.Inherited.Inherits`, `ScaleChecks.Inherited.Compatible`, `ScaleChecks.Inherited.criterion_F`, `ScaleChecks.Inherited.context_iff`, `ScaleChecks.Inherited.equalizer_iff`, `ScaleChecks.Inherited.equalizer`, `ScaleChecks.Inherited.of_preserves` |
| `eq:scale-restricted-equalizer`, `eq:scale-restricted-derivations` | `ScaleChecks.Inherited.restriction`, `ScaleChecks.Inherited.formulas`, `ScaleChecks.Inherited.extents`, `ScaleChecks.Inherited.greatest`, `ScaleChecks.Inherited.factor_residual` |
| `cor:scale-restricted-equalizer` | `ScaleChecks.Inherited.Eight.Cube`, `ScaleChecks.Inherited.Eight.adjoin`, `ScaleChecks.Inherited.Eight.space`, `ScaleChecks.Inherited.Eight.embed`, `ScaleChecks.Inherited.Eight.inherited`, `ScaleChecks.Inherited.Eight.first_two`, `ScaleChecks.Inherited.Eight.compatible`, `ScaleChecks.Inherited.Eight.zero`, `ScaleChecks.Inherited.Eight.outside`, `ScaleChecks.Inherited.Eight.agreement_points`, `ScaleChecks.Inherited.Eight.exact_equalizer`, `ScaleChecks.Inherited.Eight.singletons`, `ScaleChecks.Inherited.Eight.binary_joins`, `ScaleChecks.Inherited.Eight.not_ambient` |
| `eq:scale-coequalizer-extents`, `thm:scale-coequalizers` | `ScaleChecks.PointMaps.descends`, `ScaleChecks.PointMaps.generic` |
| `sec:small-diagrams`, adjunction before Theorem 9.1 | `ScaleChecks.SmallColimits.projectionIdeals`, `ScaleChecks.SmallColimits.identityHom`, `ScaleChecks.SmallColimits.identityHom_natural`, `ScaleChecks.SmallColimits.principalHull` |
| `eq:presentation-square`, `sec:small-diagrams` | `ScaleChecks.SmallColimits.square`, `ScaleChecks.SmallColimits.projection` |
| `eq:diagram-comparisons`, `thm:small-diagrams` | `ScaleChecks.SmallLimits.Diagram`, `ScaleChecks.SmallLimits.Arrow`, `ScaleChecks.SmallLimits.Tuples`, `ScaleChecks.SmallLimits.compareTuple`, `ScaleChecks.SmallLimits.compatible_compare`, `ScaleChecks.SmallLimits.extentBase`, `ScaleChecks.SmallLimits.extent_limit`, `ScaleChecks.SmallLimits.comparison`, `ScaleChecks.SmallLimits.extent_condition`, `ScaleChecks.SmallLimits.Condition` |
| `thm:small-diagrams` | `ScaleChecks.SmallLimits.Cone`, `ScaleChecks.SmallLimits.IsLimit`, `ScaleChecks.SmallLimits.HasLimit`, `ScaleChecks.SmallLimits.bit_joins`, `ScaleChecks.SmallLimits.bottom_tuple`, `ScaleChecks.SmallLimits.limit_onto`, `ScaleChecks.SmallLimits.limit_image`, `ScaleChecks.SmallLimits.necessary`, `ScaleChecks.SmallLimits.imageBase`, `ScaleChecks.SmallLimits.vertex`, `ScaleChecks.SmallLimits.vertex_onto`, `ScaleChecks.SmallLimits.projections`, `ScaleChecks.SmallLimits.tuple_arrow`, `ScaleChecks.SmallLimits.realized`, `ScaleChecks.SmallLimits.limit_iff` |
| `eq:diagram-comparisons`, `thm:small-diagrams` | `ScaleChecks.SmallColimits.Diagram`, `ScaleChecks.SmallColimits.CoSet`, `ScaleChecks.SmallColimits.CoSup`, `ScaleChecks.SmallColimits.Square`, `ScaleChecks.SmallColimits.SetColim`, `ScaleChecks.SmallColimits.SupColim`, `ScaleChecks.SmallColimits.Colim`, `ScaleChecks.SmallColimits.ExistsColim`, `ScaleChecks.SmallColimits.setTest`, `ScaleChecks.SmallColimits.covered`, `ScaleChecks.SmallColimits.setPart`, `ScaleChecks.SmallColimits.supPart`, `ScaleChecks.SmallColimits.assemble`, `ScaleChecks.SmallColimits.represented`, `ScaleChecks.SmallColimits.comparison`, `ScaleChecks.SmallColimits.colimit_iff` |
| `thm:small-diagrams` | `ScaleChecks.BondColimits.Universal`, `ScaleChecks.BondColimits.covered`, `ScaleChecks.BondColimits.preserves` |
| `ex:finite-chain` | `ScaleChecks.Chain.atom`, `ScaleChecks.Chain.map_atom`, `ScaleChecks.Chain.determined`, `ScaleChecks.Chain.extend`, `ScaleChecks.Chain.extend_joins`, `ScaleChecks.Chain.extend_atom`, `ScaleChecks.Chain.stages`, `ScaleChecks.Chain.inc`, `ScaleChecks.Chain.powerset_colimit`, `ScaleChecks.Chain.Bounded`, `ScaleChecks.Chain.leg`, `ScaleChecks.Chain.inc_inj`, `ScaleChecks.Chain.leg_onto`, `ScaleChecks.Chain.agree`, `ScaleChecks.Chain.set_colimit`, `ScaleChecks.Chain.comparison_inclusion`, `ScaleChecks.Chain.no_colimit` |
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
