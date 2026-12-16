module

public import LimitsChecks.Quotient
public import Std.Internal.Order.Prop

/-! # The internal-meet example on a three-point powerset -/

@[expose] public section
namespace LimitsChecks.Regression
open CharacterizationsChecks Lean.Order Lean.Order.PartialOrder Lean.Order.CompleteLattice
open Std.Internal.Order

/-- Predicate-based suprema on propositions are existential joins. -/
theorem sup_prop (S : Prop → Prop) : Sup S ↔ ∃ p, S p ∧ p := by
  constructor
  · exact sup_le S (fun p hp h ↦ ⟨p, hp, h⟩)
  · intro ⟨p, hp, h⟩
    exact le_sup S hp h

abbrev Sets := Fin 3 → Prop

def h (a : Sets) : Prop := a 0
def p (a : Sets) : Prop := a 1 ∨ a 2

theorem h_joins : PreservesJoins h := evaluation_joins 0

theorem p_joins : PreservesJoins p := by
  intro S
  apply propext
  change ((Sup S) 1 ∨ (Sup S) 2) ↔ Sup (image p S)
  rw [sup_apply, sup_apply]
  constructor
  · intro hs
    rcases hs with ha | ha
    · obtain ⟨_, ⟨a, ha, he⟩, ht⟩ := (sup_prop _).mp ha
      exact (sup_prop _).mpr ⟨p a, ⟨a, ha, rfl⟩, Or.inl (Eq.mpr he ht)⟩
    · obtain ⟨_, ⟨a, ha, he⟩, ht⟩ := (sup_prop _).mp ha
      exact (sup_prop _).mpr ⟨p a, ⟨a, ha, rfl⟩, Or.inr (Eq.mpr he ht)⟩
  · intro hs
    obtain ⟨_, ⟨a, ha, he⟩, ht⟩ := (sup_prop _).mp hs
    have ht' : p a := he.symm ▸ ht
    rcases ht' with h1 | h2
    · exact Or.inl ((sup_prop _).mpr ⟨a 1, ⟨a, ha, rfl⟩, h1⟩)
    · exact Or.inr ((sup_prop _).mpr ⟨a 2, ⟨a, ha, rfl⟩, h2⟩)

def ab : Sets := fun i ↦ i = 0 ∨ i = 1
def ac : Sets := fun i ↦ i = 0 ∨ i = 2
def ambientMeet : Sets := fun i ↦ ab i ∧ ac i

theorem ab_equalizes : h ab = p ab := propext ⟨fun _ ↦ Or.inl (Or.inr rfl), fun _ ↦ Or.inl rfl⟩
theorem ac_equalizes : h ac = p ac := propext ⟨fun _ ↦ Or.inr (Or.inr rfl), fun _ ↦ Or.inl rfl⟩

theorem ambientMeet_does_not_equalize : h ambientMeet ≠ p ambientMeet := by
  intro he
  have hm : h ambientMeet := ⟨Or.inl rfl, Or.inl rfl⟩
  have hp : p ambientMeet := he ▸ hm
  rcases hp with h1 | h2
  · have hn : ¬ ac 1 := by unfold ac; decide
    exact hn h1.2
  · have hn : ¬ ab 2 := by unfold ab; decide
    exact hn h2.1

/-- The ambient intersection really is the greatest common lower bound in the powerset. -/
theorem ambientMeet_is_meet (d : Sets) : d ⊑ ambientMeet ↔ d ⊑ ab ∧ d ⊑ ac :=
  ⟨fun hd ↦ ⟨fun i hi ↦ (hd i hi).1, fun i hi ↦ (hd i hi).2⟩,
    fun hd i hi ↦ ⟨hd.1 i hi, hd.2 i hi⟩⟩

/-- Any equalizing common lower bound is empty, so the internal meet is empty. -/
theorem internalMeet_empty (d : Sets) (he : h d = p d) (hb : d ⊑ ab) (hc : d ⊑ ac) :
    ∀ i, ¬ d i := by
  have hn1 : ¬ d 1 := fun hd ↦ (show ¬ ac 1 by unfold ac; decide) (hc 1 hd)
  have hn2 : ¬ d 2 := fun hd ↦ (show ¬ ab 2 by unfold ab; decide) (hb 2 hd)
  have hn0 : ¬ d 0 := by
    intro hd
    have hp : p d := he ▸ hd
    exact hp.elim hn1 hn2
  intro i
  match i with
  | ⟨0, _⟩ => exact hn0
  | ⟨1, _⟩ => exact hn1
  | ⟨2, _⟩ => exact hn2

end LimitsChecks.Regression
