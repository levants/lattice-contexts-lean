module

public import CharacterizationsChecks.Category
public import Mathlib.Basic.ExistsUnique

/-! # Factoring the normalized object component through the closed extents -/

@[expose] public section

namespace CharacterizationsChecks

open Lean.Order
universe u v w z

/-- A prescribed map admits a companion exactly when its normalization descends to a unique
join-preserving map on the two extent lattices. -/
theorem context_factorization_iff {X : Type u} {U : Type v} {Y : Type w} {V : Type z}
    [Lean.Order.CompleteLattice X] [Lean.Order.CompleteLattice U]
    [Lean.Order.CompleteLattice Y] [Lean.Order.CompleteLattice V]
    (I : Context X U) (J : Context Y V) (f : X → Y) :
    (∃ g, IsInfomorphism I J f g) ↔
      ∃! H : I.Extent → J.Extent,
        PreservesJoins H ∧ ∀ a, J.closeExtent (f a) = H (I.closeExtent a) := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨conceptLeft J f I, ⟨(concept_adjoint_properties hg).2.2,
      fun a ↦ Subtype.ext (normalized_invariant hg a).symm⟩, ?_⟩
    rintro H ⟨_, h⟩
    funext R
    have fixed : I.closeExtent R.val = R := Subtype.ext R.property
    exact (congrArg H fixed.symm).trans (h R.val).symm
  · rintro ⟨H, ⟨joins, factor⟩, _⟩
    apply (normalized_join_completion_iff I J f).mpr
    constructor
    · apply adjunction_preservesJoins (h := fun B ↦ (residual H B).val)
      intro a B
      change J.closeExtent (f a) ⊑ B ↔ a ⊑ (residual H B).val
      rw [factor, preservesJoins_adjunction joins]
      exact I.c_closure.le_closed_iff (residual H B).property
    · intro a
      change J.closeExtent (f (I.c a)) = J.closeExtent (f a)
      rw [factor, factor]
      exact congrArg H (Subtype.ext (I.c_closure.idem a))

end CharacterizationsChecks
