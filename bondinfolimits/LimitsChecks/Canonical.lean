module

public import LimitsChecks.SupCorrespondence

/-! # Opposite carrier orders and canonical restricted-context comparisons -/

@[expose] public section
universe u v
namespace LimitsChecks
open CharacterizationsChecks BondChecks Lean.Order Lean.Order.PartialOrder
open Lean.Order.CompleteLattice

/-- A distinct type prevents accidental use of the original attribute order. -/
structure Dual (L : Type u) where
  val : L

instance {L : Type u} [PartialOrder L] : PartialOrder (Dual L) where
  rel a b := b.val ⊑ a.val
  rel_refl := rel_refl
  rel_trans h k := rel_trans k h
  rel_antisymm {a b} h k := by
    have he : a.val = b.val := rel_antisymm k h
    cases a
    cases b
    cases he
    rfl

noncomputable instance {L : Type u} [CompleteLattice L] : CompleteLattice (Dual L) where
  toPartialOrder := inferInstance
  has_sup S := by
    let a := Sup (fun z : L ↦ ∀ b, S b → z ⊑ b.val)
    refine ⟨⟨a⟩, ?_⟩
    intro b
    constructor
    · intro h z hz
      change b.val ⊑ a at h
      change b.val ⊑ z.val
      exact rel_trans h (sup_le _ (fun _ k ↦ k z hz))
    · intro h
      exact le_sup _ h

noncomputable def canonical (L : Type u) [CompleteLattice L] : Context L (Dual L) where
  incidence a t := a ⊑ t.val
  lower_left h hb := rel_trans h hb
  lower_right h ha := rel_trans ha h
  join_left S _ h := sup_le S h
  join_right _ S h := sup_le S h

theorem canonical_F {L : Type u} [CompleteLattice L] (a : L) :
    (canonical L).F a = Dual.mk a := sup_principal (Dual.mk a)

theorem canonical_G {L : Type u} [CompleteLattice L] (t : Dual L) :
    (canonical L).G t = t.val := sup_principal t.val

theorem canonical_c {L : Type u} [CompleteLattice L] (a : L) :
    (canonical L).c a = a := by
  unfold Context.c
  rw [canonical_F, canonical_G]

theorem canonical_d {L : Type u} [CompleteLattice L] (t : Dual L) :
    (canonical L).d t = t := by
  unfold Context.d
  rw [canonical_G, canonical_F]

variable {L : Type u} {U : Type v} [CompleteLattice L] [CompleteLattice U]

noncomputable def comparisonForward (I : Context L U) : Bond (canonical L) I where
  rel := I
  row_closed := I.FGF
  col_closed t := canonical_c (I.G t)

noncomputable def comparisonBackward (I : Context L U) (hc : ∀ a, I.c a = a) :
    Bond I (canonical L) where
  rel := canonical L
  row_closed a := (canonical L).FGF a
  col_closed _ := hc _

theorem comparison_left_inverse (I : Context L U) (hc : ∀ a, I.c a = a) :
    Bond.comp (comparisonForward I) (comparisonBackward I hc) = Bond.id I := by
  apply Bond.ext
  intro a t
  rw [Bond.comp_incidence]
  change I.incidence ((canonical L).c a) t ↔ I.incidence a t
  rw [canonical_c]

theorem comparison_right_inverse (I : Context L U) (hc : ∀ a, I.c a = a) :
    Bond.comp (comparisonBackward I hc) (comparisonForward I) = Bond.id (canonical L) := by
  apply Bond.ext
  intro a t
  rw [Bond.comp_incidence]
  change (canonical L).incidence (I.c a) t ↔ (canonical L).incidence a t
  rw [hc a]

/-- The manuscript's two explicit inverse bonds for every join-closed restricted context. -/
theorem restricted_canonical_iso {X : Type u} [CompleteLattice X]
    (I : Context X U) (M : JoinClosed I.c) :
    Bond.comp (comparisonForward (restricted I M))
        (comparisonBackward (restricted I M) (restricted_c I M)) = Bond.id (restricted I M) ∧
      Bond.comp (comparisonBackward (restricted I M) (restricted_c I M))
        (comparisonForward (restricted I M)) = Bond.id (canonical M.Carrier) :=
  ⟨comparison_left_inverse _ _, comparison_right_inverse _ _⟩

end LimitsChecks
