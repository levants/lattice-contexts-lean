module

public import Init.Internal.Order

/-!
# Complete lattices and closure operators used in the manuscript

We use Lean's bundled `Lean.Order.CompleteLattice`: a partial order with a supremum for
every predicate, including the empty predicate. No distributivity or finiteness is assumed.
`⊑` in this project denotes the manuscript's lattice order `≤`.
-/

@[expose] public section

universe u v

namespace CharacterizationsChecks

open Lean.Order Lean.Order.PartialOrder Lean.Order.CompleteLattice

noncomputable abbrev Sup {X : Type u} [CompleteLattice X] (S : X → Prop) : X := sup S

theorem sup_congr {X : Type u} [CompleteLattice X] {S T : X → Prop}
    (h : ∀ x, S x ↔ T x) : Sup S = Sup T := by
  apply rel_antisymm
  · exact sup_le _ (fun x hx ↦ le_sup _ ((h x).mp hx))
  · exact sup_le _ (fun x hx ↦ le_sup _ ((h x).mpr hx))

theorem sup_principal {X : Type u} [CompleteLattice X] (x : X) :
    Sup (fun a ↦ a ⊑ x) = x := by
  exact rel_antisymm (sup_le _ (fun _ h ↦ h)) (le_sup _ rel_refl)

/-- The three closure-operator laws, with no extra assumptions. -/
structure Closure {X : Type u} [PartialOrder X] (c : X → X) : Prop where
  extensive : ∀ x, x ⊑ c x
  mono : monotone c
  idem : ∀ x, c (c x) = c x

theorem Closure.le_closed_iff {X : Type u} [PartialOrder X] {c : X → X}
    (hc : Closure c) {x b : X} (hb : c b = b) : c x ⊑ b ↔ x ⊑ b := by
  constructor
  · exact fun h ↦ rel_trans (hc.extensive x) h
  · intro h
    have h' := hc.mono _ _ h
    rw [hb] at h'
    exact h'

/-- Fixed points with their inherited order. -/
abbrev Closed {X : Type u} (c : X → X) := {x : X // c x = x}

instance {X : Type u} [PartialOrder X] (c : X → X) : PartialOrder (Closed c) where
  rel a b := a.val ⊑ b.val
  rel_refl := rel_refl
  rel_trans := rel_trans
  rel_antisymm h k := Subtype.ext (rel_antisymm h k)

/-- Closing an ambient supremum gives the supremum in the fixed-point lattice. -/
@[instance_reducible] noncomputable def closedCompleteLattice {X : Type u} [CompleteLattice X]
    {c : X → X} (hc : Closure c) : CompleteLattice (Closed c) where
  toPartialOrder := inferInstance
  has_sup S := by
    let a := Sup (fun x ↦ ∃ b : Closed c, S b ∧ b.val = x)
    refine ⟨⟨c a, hc.idem a⟩, ?_⟩
    intro b
    constructor
    · intro h z hz
      change c a ⊑ b.val at h
      change z.val ⊑ b.val
      have hz' : z.val ⊑ a := le_sup (fun x ↦ ∃ b : Closed c, S b ∧ b.val = x)
        ⟨z, hz, rfl⟩
      exact rel_trans hz' (rel_trans (hc.extensive a) h)
    · intro h
      change c a ⊑ b.val
      apply (hc.le_closed_iff b.property).mpr
      exact sup_le _ (fun _ ⟨z, hz, he⟩ ↦ he ▸ h z hz)

/-- The image of a predicate under an arbitrary function. -/
def image {X : Type u} {Y : Type v} (f : X → Y) (S : X → Prop) : Y → Prop :=
  fun y ↦ ∃ x, S x ∧ f x = y

/-- Preservation of all joins, including the empty join. -/
def PreservesJoins {X : Type u} {Y : Type v} [CompleteLattice X] [CompleteLattice Y]
    (f : X → Y) : Prop := ∀ S, f (Sup S) = Sup (image f S)

/-- An order adjunction; no monotonicity is built into the definition. -/
def Adjunction {X : Type u} {Y : Type v} [PartialOrder X] [PartialOrder Y]
    (f : X → Y) (h : Y → X) : Prop := ∀ x y, f x ⊑ y ↔ x ⊑ h y

/-- The manuscript's residual candidate, for an arbitrary function. -/
noncomputable def residual {X : Type u} {Y : Type v} [CompleteLattice X]
    [PartialOrder Y] (f : X → Y) (b : Y) : X := Sup (fun a ↦ f a ⊑ b)

theorem residual_mono {X : Type u} {Y : Type v} [CompleteLattice X] [PartialOrder Y]
    (f : X → Y) : monotone (residual f) := by
  intro b d h
  exact sup_le _ (fun a ha ↦ le_sup _ (rel_trans ha h))

theorem le_residual {X : Type u} {Y : Type v} [CompleteLattice X] [PartialOrder Y]
    {f : X → Y} {a : X} {b : Y} (h : f a ⊑ b) : a ⊑ residual f b := le_sup _ h

theorem residual_principal {X : Type u} {Y : Type v} [CompleteLattice X]
    [PartialOrder Y] {f : X → Y} {b : Y} {a : X}
    (h : ∀ x, f x ⊑ b ↔ x ⊑ a) : residual f b = a := by
  exact (sup_congr h).trans (sup_principal a)

theorem adjunction_mono {X : Type u} {Y : Type v} [PartialOrder X] [PartialOrder Y]
    {f : X → Y} {h : Y → X} (ha : Adjunction f h) : monotone f ∧ monotone h := by
  constructor
  · intro a b hab
    exact (ha a (f b)).mpr (rel_trans hab ((ha b (f b)).mp rel_refl))
  · intro b d hbd
    exact (ha (h b) d).mp (rel_trans ((ha (h b) b).mpr rel_refl) hbd)

theorem adjunction_preservesJoins {X : Type u} {Y : Type v}
    [CompleteLattice X] [CompleteLattice Y] {f : X → Y} {h : Y → X}
    (ha : Adjunction f h) : PreservesJoins f := by
  intro S
  apply rel_antisymm
  · apply (ha _ _).mpr
    apply sup_le
    intro a hS
    exact (ha a _).mp (le_sup _ ⟨a, hS, rfl⟩)
  · apply sup_le
    intro _ ⟨a, hS, he⟩
    exact he ▸ (adjunction_mono ha).1 _ _ (le_sup _ hS)

theorem preservesJoins_mono {X : Type u} {Y : Type v}
    [CompleteLattice X] [CompleteLattice Y] {f : X → Y} (hf : PreservesJoins f) :
    monotone f := by
  intro a b hab
  have hb : Sup (fun x ↦ x = a ∨ x = b) = b := by
    apply rel_antisymm
    · apply sup_le
      intro x hx
      rcases hx with rfl | rfl
      · exact hab
      · exact rel_refl
    · exact le_sup _ (Or.inr rfl)
  have he := hf (fun x ↦ x = a ∨ x = b)
  rw [hb] at he
  rw [he]
  exact le_sup _ ⟨a, Or.inl rfl, rfl⟩

theorem preservesJoins_adjunction {X : Type u} {Y : Type v}
    [CompleteLattice X] [CompleteLattice Y] {f : X → Y} (hf : PreservesJoins f) :
    Adjunction f (residual f) := by
  intro a b
  constructor
  · exact le_residual
  · intro h
    have counit : f (residual f b) ⊑ b := by
      rw [residual, hf]
      exact sup_le _ (fun _ ⟨x, hx, he⟩ ↦ he ▸ hx)
    exact rel_trans (preservesJoins_mono hf _ _ h) counit

end CharacterizationsChecks
