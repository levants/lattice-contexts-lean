module

public import LimitsChecks.Equalizers

/-!
# Functional products and coproducts

The incidence law uses arbitrary functions. Join preservation, including the empty join,
is imposed separately and is used exactly for factorization and uniqueness.
-/

@[expose] public section
universe u v w x y
namespace LimitsChecks
open CharacterizationsChecks BondChecks Lean.Order Lean.Order.PartialOrder
open Lean.Order.CompleteLattice

variable {T : Type u} {X : T → Type v} [∀ t, CompleteLattice (X t)]

noncomputable def bottom {A : Type v} [CompleteLattice A] : A := Sup (fun _ ↦ False)

theorem bottom_le {A : Type v} [CompleteLattice A] (a : A) : bottom ⊑ a :=
  sup_le _ (fun _ h ↦ h.elim)

noncomputable def insert (t : T) (a : X t) : ∀ s, X s := by
  classical
  exact fun s ↦ if h : s = t then h ▸ a else bottom

theorem insert_self (t : T) (a : X t) : insert t a t = a := by
  classical
  simp [insert]

theorem insert_other (t s : T) (a : X t) (h : s ≠ t) : insert t a s = bottom := by
  classical
  simp [insert, h]

theorem insert_le (t : T) (a : X t) (b : ∀ s, X s) : insert t a ⊑ b ↔ a ⊑ b t := by
  constructor
  · intro h
    have ht := h t
    rw [insert_self] at ht
    exact ht
  · intro h s
    classical
    by_cases he : s = t
    · subst s
      rw [insert_self]
      exact h
    · rw [insert_other t s a he]
      exact bottom_le _

theorem insert_joins (t : T) : PreservesJoins (insert (X := X) t) :=
  adjunction_preservesJoins (insert_le t)

theorem tuple_decomposition (a : ∀ t, X t) : a = iSup (fun t ↦ insert t (a t)) := by
  apply rel_antisymm
  · intro t
    have h := le_iSup (fun s ↦ insert s (a s)) t t
    rw [insert_self] at h
    exact h
  · exact iSup_le _ (fun t ↦ (insert_le t _ _).mpr rel_refl)

theorem preserves_iSup {A : Type v} {B : Type w} [CompleteLattice A] [CompleteLattice B]
    {f : A → B} (hf : PreservesJoins f) (a : T → A) :
    f (iSup a) = iSup (fun t ↦ f (a t)) := by
  rw [iSup, hf]
  apply sup_congr
  intro b
  constructor
  · intro ⟨_, ⟨t, he⟩, hf⟩
    exact ⟨t, (congrArg f he).trans hf⟩
  · intro ⟨t, he⟩
    exact ⟨a t, ⟨t, rfl⟩, he⟩

theorem preserves_bottom {A : Type v} {B : Type w} [CompleteLattice A] [CompleteLattice B]
    {f : A → B} (hf : PreservesJoins f) : f bottom = bottom := by
  rw [bottom, hf]
  exact sup_congr (fun _ ↦ ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ h.elim⟩)

theorem coordinateMap_joins {A : Type x} [CompleteLattice A]
    (f : ∀ t, A → X t) (hf : ∀ t, PreservesJoins (f t)) :
    PreservesJoins (fun a t ↦ f t a) := by
  intro S
  apply funext
  intro t
  rw [sup_apply]
  change f t (Sup S) = _
  rw [hf t S]
  apply sup_congr
  intro b
  constructor
  · intro ⟨a, ha, he⟩
    exact ⟨fun s ↦ f s a, ⟨a, ha, rfl⟩, he⟩
  · intro ⟨_, ⟨a, ha, he⟩, hb⟩
    exact ⟨a, ha, (congrArg (fun z ↦ z t) he).trans hb⟩

theorem combinedMap_joins {A : Type x} [CompleteLattice A]
    (g : ∀ t, X t → A) (hg : ∀ t, PreservesJoins (g t)) :
    PreservesJoins (fun a : ∀ t, X t ↦ iSup (fun t ↦ g t (a t))) := by
  intro S
  apply rel_antisymm
  · apply iSup_le
    intro t
    rw [sup_apply, hg t]
    apply sup_le
    intro _ ⟨_, ⟨a, ha, he⟩, hb⟩
    have h := rel_trans (le_iSup (fun s ↦ g s (a s)) t)
      (le_sup (image (fun a ↦ iSup (fun s ↦ g s (a s))) S) ⟨a, ha, rfl⟩)
    exact hb ▸ (he ▸ h)
  · apply sup_le
    intro _ ⟨a, ha, he⟩
    rw [← he]
    apply iSup_le
    intro t
    exact rel_trans (preservesJoins_mono (hg t) _ _ ((le_sup S ha) t))
      (le_iSup (fun s ↦ g s ((Sup S) s)) t)

theorem combination_insert {A : Type x} [CompleteLattice A]
    (g : ∀ t, X t → A) (hg : ∀ t, PreservesJoins (g t)) (t : T) (a : X t) :
    iSup (fun s ↦ g s (insert t a s)) = g t a := by
  apply rel_antisymm
  · apply iSup_le
    intro s
    classical
    by_cases he : s = t
    · subst s
      rw [insert_self]
      exact rel_refl
    · rw [insert_other t s a he, preserves_bottom (hg s)]
      exact bottom_le _
  · have h := le_iSup (fun s ↦ g s (insert t a s)) t
    rw [insert_self] at h
    exact h

variable {U : T → Type w} [∀ t, CompleteLattice (U t)]
variable {A : Type x} {B : Type y} [CompleteLattice A] [CompleteLattice B]

/-- Proposition on combined functional components, without join assumptions. -/
noncomputable def combinedInfo (I : Context A B) (J : ∀ t, Context (X t) (U t))
    (a : ∀ t, Info I (J t)) : Info I (coordinate J) where
  obj x t := (a t).obj x
  attr b := iSup (fun t ↦ (a t).attr (b t))
  law x b := (incidence_iSup_right I x _).trans
    ⟨fun h t ↦ ((a t).law x (b t)).mp (h t),
      fun h t ↦ ((a t).law x (b t)).mpr (h t)⟩

noncomputable def functionalProjection (J : ∀ t, Context (X t) (U t)) (t : T) :
    Info (coordinate J) (J t) where
  obj a := a t
  attr := insert t
  law a b := by
    constructor
    · intro h
      have ht := h t
      rw [insert_self] at ht
      exact ht
    · intro h s
      classical
      by_cases he : s = t
      · subst s
        rw [insert_self]
        exact h
      · rw [insert_other t s b he]
        exact (J s).join_right (a s) (fun _ ↦ False) (fun _ h ↦ h.elim)

/-- Raw factorization holds when contravariant components preserve the empty join. -/
theorem functional_factorization (I : Context A B) (J : ∀ t, Context (X t) (U t))
    (a : ∀ t, Info I (J t)) (hg : ∀ t, PreservesJoins (a t).attr) (t : T) :
    Info.comp (functionalProjection J t) (combinedInfo I J a) = a t := by
  apply Info.ext
  · rfl
  · exact funext (combination_insert (fun s ↦ (a s).attr) hg t)

theorem functional_unique (I : Context A B) (J : ∀ t, Context (X t) (U t))
    (a : ∀ t, Info I (J t)) (b : Info I (coordinate J))
    (hg : PreservesJoins b.attr) (h : ∀ t, Info.comp (functionalProjection J t) b = a t) :
    b = combinedInfo I J a := by
  apply Info.ext
  · apply funext
    intro x
    exact funext (fun t ↦ congrArg (fun z ↦ z.obj x) (h t))
  · apply funext
    intro z
    change b.attr z = iSup (fun t ↦ (a t).attr (z t))
    calc
      b.attr z = b.attr (iSup (fun t ↦ insert t (z t))) :=
        congrArg b.attr (tuple_decomposition z)
      _ = iSup (fun t ↦ b.attr (insert t (z t))) := preserves_iSup hg _
      _ = iSup (fun t ↦ (a t).attr (z t)) :=
        congrArg iSup (funext (fun t ↦ congrArg (fun p ↦ p.attr (z t)) (h t)))

end LimitsChecks
