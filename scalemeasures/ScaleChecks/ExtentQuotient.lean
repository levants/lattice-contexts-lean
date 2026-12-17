module

public import ScaleChecks.Bridge

/-! # Universal property of the quotient of closed values -/
@[expose] public section
noncomputable section
namespace ScaleChecks
open CharacterizationsChecks LimitsChecks Lean.Order Lean.Order.PartialOrder
open Lean.Order.CompleteLattice
open scoped Std.Internal.Order
universe u
variable {X U Y V E W Z T : Type u}
variable [Lean.Order.CompleteLattice X] [Lean.Order.CompleteLattice U]
variable [Lean.Order.CompleteLattice Y] [Lean.Order.CompleteLattice V]
variable [Lean.Order.CompleteLattice E] [Lean.Order.CompleteLattice W]
variable [Lean.Order.CompleteLattice Z] [Lean.Order.CompleteLattice T]
variable {I : Context X U} {J : Context Y V} {D : Context E W} {K : Context Z T}
variable {f g : X → Y}

/-- The right adjoint of an extent map coequalizing the normalized maps
takes its values in the residual equalizer H. -/
theorem right_in_H (hf : Scale I J f) (hg : Scale I J g)
    (k : Closed J.c → E) (hk : PreservesJoins k)
    (eq : ∀ a : Closed I.c, k (normalized J f a.val) = k (normalized J g a.val)) (z : E) :
    Stable J f g (residual k z).val := by
  refine ⟨(residual k z).property, fun x ↦ ?_⟩
  rw [← normalized_le_iff J f x (residual k z), ← normalized_le_iff J g x (residual k z),
    ← preservesJoins_adjunction hk, ← preservesJoins_adjunction hk]
  have h := eq (closeObject I x)
  change k (normalized J f (I.c x)) = k (normalized J g (I.c x)) at h
  rw [hf.norm.2, hg.norm.2] at h
  rw [h]

/-- The quotient in Sup, with inherited order on the residual equalizer. -/
theorem sup_coequalizer (hf : Scale I J f) (hg : Scale I J g) :
    let := closedCompleteLattice (reflector J f g)
    let q := fun a : Closed J.c ↦
      (⟨_, (reflector J f g).idem a.val⟩ : Closed (reflect J f g))
    (∀ a : Closed I.c, q (normalized J f a.val) = q (normalized J g a.val)) ∧
    ∀ k : Closed J.c → E, PreservesJoins k →
    (∀ a : Closed I.c, k (normalized J f a.val) = k (normalized J g a.val)) →
    ∃! l : Closed (reflect J f g) → E, PreservesJoins l ∧ l ∘ q = k := by
  let := closedCompleteLattice (reflector J f g)
  let q := fun a : Closed J.c ↦
    (⟨_, (reflector J f g).idem a.val⟩ : Closed (reflect J f g))
  let incl := fun b : Closed (reflect J f g) ↦
    (⟨b.val, ((reflect_fixed _).mp b.property).1⟩ : Closed J.c)
  refine ⟨fun a ↦ Subtype.ext ?_, ?_⟩
  · change reflect J f g (J.c (f a.val)) = reflect J f g (J.c (g a.val))
    rw [reflect_close, reflect_close, reflect_pair]
  intro k hk eq
  let r := fun z ↦ (⟨_, (reflect_fixed _).mpr (right_in_H hf hg k hk eq z)⟩ :
    Closed (reflect J f g))
  have adj : Adjunction (k ∘ incl) r := fun b z ↦ preservesJoins_adjunction hk (incl b) z
  have fac : (k ∘ incl) ∘ q = k := by
    funext a
    have test (z : E) : (k ∘ incl) (q a) ⊑ z ↔ k a ⊑ z :=
      (adj (q a) z).trans ((reflect_test (right_in_H hf hg k hk eq z) a.val).trans
        (preservesJoins_adjunction hk a z).symm)
    exact rel_antisymm ((test _).mpr rel_refl) ((test _).mp rel_refl)
  refine ⟨_, ⟨adjunction_preservesJoins adj, fac⟩, fun l hl ↦ ?_⟩
  funext b
  obtain ⟨a, rfl⟩ := (extent_quotient J f g).2 b
  exact congrFun (hl.2.trans fac.symm) a

end ScaleChecks
end
