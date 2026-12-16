module

public import BondChecks

/-!
# Indexed joins, meets, and join-closed carriers

All index types may be empty. A join-closed subset need not be closed under ambient meets.
-/

@[expose] public section

universe u v w
namespace LimitsChecks
open CharacterizationsChecks Lean.Order Lean.Order.PartialOrder Lean.Order.CompleteLattice

noncomputable def iSup {T : Type v} {X : Type u} [CompleteLattice X] (f : T → X) : X :=
  Sup (fun a ↦ ∃ t, f t = a)

noncomputable def iInf {T : Type v} {X : Type u} [CompleteLattice X] (f : T → X) : X :=
  Sup (fun a ↦ ∀ t, a ⊑ f t)

theorem le_iSup {T : Type v} {X : Type u} [CompleteLattice X] (f : T → X) (t : T) :
    f t ⊑ iSup f := le_sup _ ⟨t, rfl⟩

theorem iSup_le {T : Type v} {X : Type u} [CompleteLattice X] (f : T → X) {a : X}
    (h : ∀ t, f t ⊑ a) : iSup f ⊑ a := sup_le _ (fun _ ⟨t, he⟩ ↦ he ▸ h t)

theorem iInf_le {T : Type v} {X : Type u} [CompleteLattice X] (f : T → X) (t : T) :
    iInf f ⊑ f t := sup_le _ (fun _ h ↦ h t)

theorem le_iInf {T : Type v} {X : Type u} [CompleteLattice X] (f : T → X) {a : X}
    (h : ∀ t, a ⊑ f t) : a ⊑ iInf f := le_sup _ h

theorem iInf_congr {T : Type v} {X : Type u} [CompleteLattice X] {f g : T → X}
    (h : ∀ t, f t = g t) : iInf f = iInf g := congrArg iInf (funext h)

theorem sup_apply {T : Type v} {X : T → Type u} [∀ t, CompleteLattice (X t)]
    (S : (∀ t, X t) → Prop) (t : T) :
    (Sup S) t = Sup (image (fun a ↦ a t) S) := by
  apply rel_antisymm
  · have h : Sup S ⊑ (fun t ↦ Sup (image (fun a ↦ a t) S)) :=
      sup_le _ (fun a ha t ↦ le_sup _ ⟨a, ha, rfl⟩)
    exact h t
  · exact sup_le _ (fun _ ⟨a, ha, he⟩ ↦ he ▸ (le_sup S ha) t)

theorem closed_iInf {T : Type v} {X : Type u} [CompleteLattice X] {c : X → X}
    (hc : Closure c) (f : T → X) (hf : ∀ t, c (f t) = f t) :
    c (iInf f) = iInf f := by
  apply rel_antisymm
  · apply le_iInf
    intro t
    have h := hc.mono _ _ (iInf_le f t)
    rw [hf t] at h
    exact h
  · exact hc.extensive _

/-- Inherited order and closed ambient joins; no ambient-meet hypothesis. -/
structure JoinClosed {X : Type u} [CompleteLattice X] (c : X → X) where
  closure : Closure c
  mem : X → Prop
  fixed : ∀ a, mem a → c a = a
  joins : ∀ S, (∀ a, S a → mem a) → mem (c (Sup S))

namespace JoinClosed
variable {X : Type u} [CompleteLattice X] {c : X → X}
abbrev Carrier (M : JoinClosed c) := {a : X // M.mem a}

instance (M : JoinClosed c) : PartialOrder M.Carrier where
  rel a b := a.val ⊑ b.val
  rel_refl := rel_refl
  rel_trans := rel_trans
  rel_antisymm h k := Subtype.ext (rel_antisymm h k)

noncomputable instance (M : JoinClosed c) : CompleteLattice M.Carrier where
  toPartialOrder := inferInstance
  has_sup S := by
    let a := Sup (image (fun z : M.Carrier ↦ z.val) S)
    refine ⟨⟨c a, M.joins _ (fun _ ⟨z, _, he⟩ ↦ he ▸ z.property)⟩, ?_⟩
    intro b
    constructor
    · intro h z hz
      change c a ⊑ b.val at h
      change z.val ⊑ b.val
      exact rel_trans (le_sup _ ⟨z, hz, rfl⟩) (rel_trans (M.closure.extensive a) h)
    · intro h
      apply (M.closure.le_closed_iff (M.fixed b.val b.property)).mpr
      exact sup_le _ (fun _ ⟨z, hz, he⟩ ↦ he ▸ h z hz)

theorem sup_val (M : JoinClosed c) (S : M.Carrier → Prop) :
    (Sup S).val = c (Sup (image (fun z : M.Carrier ↦ z.val) S)) := by
  let a := Sup (image (fun z : M.Carrier ↦ z.val) S)
  let b : M.Carrier := ⟨c a, M.joins _ (fun _ ⟨z, _, he⟩ ↦ he ▸ z.property)⟩
  apply rel_antisymm
  · change Sup S ⊑ b
    apply sup_le
    intro z hz
    change z.val ⊑ c a
    exact rel_trans (le_sup _ ⟨z, hz, rfl⟩) (M.closure.extensive a)
  · apply (M.closure.le_closed_iff (M.fixed (Sup S).val (Sup S).property)).mpr
    exact sup_le _ (fun _ ⟨z, hz, he⟩ ↦ he ▸ le_sup S hz)

end JoinClosed

variable {X : Type u} {U : Type v} [CompleteLattice X] [CompleteLattice U]

theorem incidence_iSup_left (I : Context X U) {T : Type w} (f : T → X) (t : U) :
    I.incidence (iSup f) t ↔ ∀ s, I.incidence (f s) t :=
  ⟨fun h s ↦ I.lower_left (le_iSup f s) h,
    fun h ↦ I.join_left _ t (fun _ ⟨s, he⟩ ↦ he ▸ h s)⟩

theorem incidence_iSup_right (I : Context X U) {T : Type w} (a : X) (f : T → U) :
    I.incidence a (iSup f) ↔ ∀ s, I.incidence a (f s) :=
  incidence_iSup_left I.transpose f a

theorem G_iSup (I : Context X U) {T : Type w} (f : T → U) :
    I.G (iSup f) = iInf (fun s ↦ I.G (f s)) := by
  apply rel_antisymm
  · exact le_iInf _ (fun s ↦ I.G_antitone (le_iSup f s))
  · apply (I.incidence_iff_le_G _ _).mp
    apply (incidence_iSup_right I _ f).mpr
    intro s
    exact (I.incidence_iff_le_G _ _).mpr (iInf_le _ s)

theorem F_iSup (I : Context X U) {T : Type w} (f : T → X) :
    I.F (iSup f) = iInf (fun s ↦ I.F (f s)) := G_iSup I.transpose f

end LimitsChecks
