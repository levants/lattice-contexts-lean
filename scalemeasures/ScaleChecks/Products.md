# Products and coproducts

The proofs in `ScaleChecks/Products.lean` use exact functions. They spell
out existence and uniqueness for arbitrary test contexts. No equality
of arrows is weakened to equality after taking closure. Coproducts are
small in an arbitrary fixed universe, shared by the index type and the
carriers. The product calculation allows independent universes.

| Manuscript locator | Checked declarations |
| --- | --- |
| `eq:scale-product-context` and the derivations immediately following | `LimitsChecks.coordinate`, `LimitsChecks.coordinate_F`, `LimitsChecks.coordinate_G`, `LimitsChecks.coordinate_c`, `LimitsChecks.coordinate_d`, `ScaleChecks.product_extents` |
| `prop:scale-products` | `ScaleChecks.scale_projection`, `ScaleChecks.scale_pair`, `ScaleChecks.scale_product`, `ScaleChecks.scale_coordinate` |
| `eq:scale-product-pairing-residual` | `ScaleChecks.pair_bound`, `ScaleChecks.pair_residual` |
| `eq:scale-product-map-residual` | `ScaleChecks.coordinate_residual` |
| Identities, composition and terminal case after `prop:scale-products` | `ScaleChecks.coordinate_id`, `ScaleChecks.coordinate_comp`, `ScaleChecks.empty_product` |
| Product preservation at the end of `sec:scale-limits-colimits` | `ScaleChecks.normalized_pair`, `ScaleChecks.induced_projection`, `ScaleChecks.bond_preserves_product`, `LimitsChecks.bond_product` |
| Test contexts following `lem:scale-fiber-realization` | `ScaleChecks.Coproduct.total`, `ScaleChecks.Coproduct.to_total`, `ScaleChecks.Coproduct.separated_incidence`, `ScaleChecks.Coproduct.separated_c` |
| `thm:scale-coproducts`, universal property and criterion | `ScaleChecks.Coproduct.IsSum`, `ScaleChecks.Coproduct.HasSum`, `ScaleChecks.Coproduct.criterion`, `ScaleChecks.Coproduct.no_initial` |
| Necessity in `thm:scale-coproducts` | `ScaleChecks.Coproduct.jointly_surjective`, `ScaleChecks.Coproduct.scale_test`, `ScaleChecks.Coproduct.exists_detected`, `ScaleChecks.Coproduct.test_mono`, `ScaleChecks.Coproduct.necessity` |
| Sufficiency in `thm:scale-coproducts` | `ScaleChecks.Coproduct.select_factor`, `ScaleChecks.Coproduct.collapse_onto`, `ScaleChecks.Coproduct.injection_bound`, `ScaleChecks.Coproduct.mediator_bound`, `ScaleChecks.Coproduct.realized_sum` |
| Examples following `thm:scale-coproducts` | `ScaleChecks.Coproduct.one_product`, `ScaleChecks.Coproduct.one_coproduct`, `ScaleChecks.Coproduct.separated_pair` |

The two-element chain is the powerset of a singleton. Complement on
attributes translates the empty base relation into order incidence.
The two detecting maps are monotone because their target has identity
closure. The argument uses the top extent as a common upper bound of
the two detected points. The existence construction chooses any one
factor when all extent lattices are singletons. Its extent lattice then
serves as the one-element base. The disjoint union is the dependent
sum of the object carriers.
