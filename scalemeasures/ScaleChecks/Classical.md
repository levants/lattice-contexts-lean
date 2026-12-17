# Classical and topological comparison

In `ScaleChecks/Classical.lean`, predicates represent subsets ordered by
inclusion. The classical scale condition tests inverse images of every
fixed subset. All point carriers may be empty. The correspondence with
concept pairs uses the two derivation equations on the very same subsets.
The proofs of the upper squares are equalities of Mathlib functors.

| Manuscript locator | Checked declarations |
| --- | --- |
| `eq:comparison-powerset-lift` | `BondChecks.power`, `BondChecks.power_F`, `BondChecks.power_G`, `BondChecks.raw_c`, `BondChecks.raw_d` |
| `prop:classical-scale-measures` | `ScaleChecks.Classical.PointScale`, `ScaleChecks.Classical.classical_iff`, `ScaleChecks.Classical.point_id`, `ScaleChecks.Classical.point_comp`, `CharacterizationsChecks.image_id`, `CharacterizationsChecks.image_comp`, `CharacterizationsChecks.image_faithful` |
| `eq:classical-specialization` | `ScaleChecks.Classical.residual_image`, `CharacterizationsChecks.image_preimage_adjunction`, `CharacterizationsChecks.preimage_comp` |
| `eq:closure-system-context` | `CharacterizationsChecks.ClosureSpace.theta`, `CharacterizationsChecks.ClosureSpace.theta_F`, `CharacterizationsChecks.ClosureSpace.theta_G`, `CharacterizationsChecks.ClosureSpace.theta_c`, `CharacterizationsChecks.ClosureSpace.theta_d` |
| `cor:closure-continuous-scale-measures` and the constant-top example | `ScaleChecks.Classical.theta_residual`, `ScaleChecks.Classical.theta_iff`, `ScaleChecks.Classical.compatibility_insufficient` |
| `eq:closure-space-continuity` and the adjunction on closed subsets | `ScaleChecks.Classical.point_iff`, `ScaleChecks.Classical.point_preimage_iff`, `CharacterizationsChecks.point_closed_adjunction`, `ScaleChecks.Classical.nonclosed_image` |
| `eq:topology-comparison-scale` | `ScaleChecks.Classical.topology_iff`, `ScaleChecks.Classical.topology_identity` |
| `prop:context-category-comparison`, classical maps and lift laws | `ScaleChecks.Classical.preimage_down`, `ScaleChecks.Classical.forget`, `ScaleChecks.Classical.forget_laws`, `BondChecks.PointInfo.lift`, `BondChecks.PointInfo.lift_faithful`, `BondChecks.Categorical.classicalInfoPower`, `ScaleChecks.Classical.Bundled.pointForget`, `ScaleChecks.Classical.Bundled.pointLift` |
| `prop:context-category-comparison`, failure of fullness and faithfulness | `ScaleChecks.Classical.lifts_not_full`, `ScaleChecks.Classical.forget_not_faithful`, `ScaleChecks.Classical.diagonal_closed`, `ScaleChecks.Classical.empty_closed`, `ScaleChecks.Classical.forget_not_full`, `ScaleChecks.Classical.Bundled.power_not_full`, `ScaleChecks.Classical.Bundled.pointForget_limits` |
| After `prop:context-category-comparison`, conjunction and clarification | `ScaleChecks.Classical.diagonal_conjunction`, `ScaleChecks.Classical.companion_criterion`, `ScaleChecks.Classical.clarified_faithful` |
| `eq:classical-concept-context-comparison` | `ScaleChecks.Classical.closed_rectangle`, `ScaleChecks.Classical.classical_pairs` |
| `eq:classical-concept-comparison-maps` | `ScaleChecks.Classical.closed_image`, `ScaleChecks.Classical.closed_image_adjunction`, `ScaleChecks.Classical.residual_image` |
| `eq:scale-bond-rectangle-lift` and the classical induced bond | `BondChecks.ClassicalBond.lift`, `BondChecks.Categorical.classicalEquivalence`, `ScaleChecks.Classical.pointBond`, `ScaleChecks.Classical.pointBond_id`, `ScaleChecks.Classical.pointBond_comp`, `ScaleChecks.Classical.rectangle_square`, `ScaleChecks.Classical.lift_bond` |
| Counterexamples after `eq:scale-bond-rectangle-lift` | `ScaleChecks.Classical.pointBond_not_full`, `ScaleChecks.Classical.pointBond_not_faithful`, `ScaleChecks.Classical.Bundled.pointInduced_limits` |
| `cor:scale-bond-concepts`, upper squares in `eq:context-category-diagram` | `ScaleChecks.Classical.Bundled.upper_left`, `ScaleChecks.Classical.Bundled.upper_right` |
| `cor:topological-scale-functor` and `eq:topological-scale-factorization` | `ScaleChecks.Classical.top_factorization`, `ScaleChecks.Classical.Bundled.topScale`, `ScaleChecks.Classical.Bundled.top_square`, `ScaleChecks.Classical.topology_not_full`, `ScaleChecks.Classical.Bundled.top_not_full` |
| Closure spaces and unique companions after `cor:topological-scale-functor` | `CharacterizationsChecks.ClosureSpace.theta_companion_unique`, `ScaleChecks.Classical.Bundled.thetaInfo`, `ScaleChecks.Classical.Bundled.thetaScale`, `ScaleChecks.Classical.Bundled.theta_factor`, `ScaleChecks.Classical.Bundled.asSpace`, `ScaleChecks.Classical.Bundled.closure_not_full` |

The bundled category `ScaleChecks.Classical.Bundled.Top` uses Mathlib's
`TopologicalSpace` and `Continuous` directly. Its embedding into closure
spaces has both `Full` and `Faithful` instances. Faithfulness of the three
direct-image functors `pointLift`, `thetaScale` and `topScale` is also
registered by instances. Mathlib orders topologies by reverse inclusion.
For the counterexamples, `Unit` and `Bool` have one and two points
respectively. The two-element powerset in the reversal and constant-top
examples is the powerset of `Unit`. The indiscrete topology and discrete
topology enter only where explicitly indicated.
