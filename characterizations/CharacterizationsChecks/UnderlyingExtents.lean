module

public import CharacterizationsChecks.Powersets

/-! # Ordinary derivations on the underlying carriers of a lattice-theoretic context -/

@[expose] public section

namespace CharacterizationsChecks

open Lean.Order Lean.Order.PartialOrder
open scoped Std.Internal.Order

universe u v w z

variable {X : Type u} {U : Type v} {Y : Type w} {V : Type z}
variable [CompleteLattice X] [CompleteLattice U] [CompleteLattice Y] [CompleteLattice V]

/-- In an ordinary context, the first derivation collects all common attributes. -/
def commonAttributes (R : X → U → Prop) (S : X → Prop) (t : U) : Prop :=
  ∀ x, S x → R x t

/-- In an ordinary context, the second derivation collects all common objects. -/
def commonObjects (R : X → U → Prop) (T : U → Prop) (x : X) : Prop :=
  ∀ t, T t → R x t

theorem commonAttributes_le (I : Context X U) (S : X → Prop) (t : U) :
    commonAttributes I.incidence S t ↔ t ⊑ I.F (Sup S) := by
  rw [← I.incidence_iff_le_F]
  exact ⟨I.join_left S t, fun h a ha ↦ I.lower_left (le_sup S ha) h⟩

/-- The ordinary extent closure of any subset is the full principal ideal of its closed join. -/
theorem underlying_extent_closure (I : Context X U) (S : X → Prop) :
    commonObjects I.incidence (commonAttributes I.incidence S) = (fun x ↦ x ⊑ I.c (Sup S)) := by
  funext x
  apply propext
  rw [show I.c (Sup S) = I.G (I.F (Sup S)) from rfl, ← I.incidence_iff_le_G]
  constructor
  · exact fun h ↦ h _ ((commonAttributes_le I S _).mpr rel_refl)
  · exact fun h _ ht ↦ I.lower_right ((commonAttributes_le I S _).mp ht) h

/-- The transposed formula computes the ordinary intent closure, including the empty input. -/
theorem underlying_intent_closure (I : Context X U) (T : U → Prop) :
    commonAttributes I.incidence (commonObjects I.incidence T) = (fun t ↦ t ⊑ I.d (Sup T)) :=
  underlying_extent_closure I.transpose T

/-- The fixed ordinary extents are exactly the principal ideals of closed carrier elements. -/
theorem underlying_extent_iff (I : Context X U) (S : X → Prop) :
    commonObjects I.incidence (commonAttributes I.incidence S) = S ↔
      ∃ c : Closed I.c, S = (fun x ↦ x ⊑ c.val) := by
  rw [underlying_extent_closure]
  constructor
  · exact fun h ↦ ⟨⟨I.c (Sup S), I.c_closure.idem _⟩, h.symm⟩
  · rintro ⟨c, rfl⟩
    rw [sup_principal, c.property]

/-- Proposition 3.8, with both double derivations and the image inclusion written literally. -/
theorem underlying_derivation_completion_iff (I : Context X U) (J : Context Y V) (f : X → Y) :
    (∃ g, IsInfomorphism I J f g) ↔
      ∀ S, image f (commonObjects I.incidence (commonAttributes I.incidence S)) ⊑
        commonObjects J.incidence (commonAttributes J.incidence (image f S)) := by
  rw [set_continuity_completion_iff]
  simp only [underlying_extent_closure]
  constructor
  · exact fun h S _ ⟨a, ha, he⟩ ↦ he ▸ h S a ha
  · exact fun h S a ha ↦ h S (f a) ⟨a, ha, rfl⟩

end CharacterizationsChecks
