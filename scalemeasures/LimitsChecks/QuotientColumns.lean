module

public import LimitsChecks.Order
public import Mathlib.Data.Set.Image

/-! # Complete lattice on quotient classes ordered by their columns -/

@[expose] public section
namespace LimitsChecks.QuotientColumns

open CharacterizationsChecks Lean.Order Lean.Order.PartialOrder

universe u v

/-- A nonempty fiber has a chosen bottom and, when possible, a different top. -/
@[instance_reducible] noncomputable def fiberLattice (A : Type u) (inh : Nonempty A) :
    Lean.Order.CompleteLattice A := by
  classical
  let lo := Classical.choice inh
  let hi := if h : ∃ x : A, x ≠ lo then h.choose else lo
  have collapse (e : hi = lo) (a : A) : a = lo := by
    by_contra ha
    have h : ∃ x : A, x ≠ lo := ⟨a, ha⟩
    exact h.choose_spec ((dite_eq_left h).symm.trans e)
  let ord : Lean.Order.PartialOrder A := {
    rel := fun a b ↦ a = b ∨ a = lo ∨ b = hi
    rel_refl := Or.inl rfl
    rel_trans := by
      intro a b c h k
      change a = b ∨ a = lo ∨ b = hi at h
      change b = c ∨ b = lo ∨ c = hi at k
      by_cases e : hi = lo
      · exact Or.inr (Or.inl (collapse e a))
      · grind only
    rel_antisymm := by
      intro a b h k
      change a = b ∨ a = lo ∨ b = hi at h
      change b = a ∨ b = lo ∨ a = hi at k
      by_cases e : hi = lo
      · exact (collapse e a).trans (collapse e b).symm
      · grind only }
  refine { toPartialOrder := ord, has_sup := ?_ }
  intro S
  by_cases h : ∃ x, S x ∧ x ≠ lo
  · obtain ⟨x, hx, hne⟩ := h
    by_cases only : ∀ y, S y → y = lo ∨ y = x
    · refine ⟨x, fun y ↦ ⟨?_, fun bound ↦ bound x hx⟩⟩
      intro hxy a ha
      rcases only a ha with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact hxy
    · refine ⟨hi, fun y ↦ ⟨?_, ?_⟩⟩
      · intro hiy a ha
        exact ord.rel_trans (Or.inr (Or.inr rfl)) hiy
      · intro bound
        by_contra hn
        have hy : y ≠ hi := fun e ↦ hn (Or.inl e.symm)
        have all (a : A) (ha : S a) : a = y ∨ a = lo := by
          have hab : a = y ∨ a = lo ∨ y = hi := bound a ha
          grind
        exact only (by grind)
  · refine ⟨lo, fun y ↦ ⟨?_, fun _ ↦ Or.inr (Or.inl rfl)⟩⟩
    intro _ a ha
    exact Or.inr (Or.inl (by grind))

variable {Q : Type u} {M : Type v} (col : Q → Set M)

abbrev Column := Set.range col
abbrev fiber (B : Column col) := {x : Q // col x = B.val}

noncomputable instance (B : Column col) :
    Lean.Order.CompleteLattice (fiber col B) :=
  fiberLattice _ (let ⟨x, hx⟩ := B.property; ⟨⟨x, hx⟩⟩)

/-- Strict reverse inclusion between columns and the flat order within each fiber. -/
def Below (x y : Q) : Prop :=
  col y ⊆ col x ∧ ∀ (B : Column col) (hx : col x = B.val) (hy : col y = B.val),
    (⟨x, hx⟩ : fiber col B) ⊑ ⟨y, hy⟩

@[instance_reducible] def columnOrder : Lean.Order.PartialOrder Q where
  rel := Below col
  rel_refl := ⟨fun _ h ↦ h, fun _ _ _ ↦ rel_refl⟩
  rel_trans := by
    intro x y z h k
    refine ⟨k.1.trans h.1, ?_⟩
    intro B hx hz
    have hy : col y = B.val := Set.Subset.antisymm (hx ▸ h.1) (hz ▸ k.1)
    exact rel_trans (h.2 B hx hy) (k.2 B hy hz)
  rel_antisymm := by
    intro x y h k
    let B : Column col := ⟨col x, x, rfl⟩
    have hy : col y = B.val := Set.Subset.antisymm h.1 k.1
    exact congrArg Subtype.val (rel_antisymm (h.2 B rfl hy) (k.2 B hy rfl))

/-- Intersections of columns, including the empty intersection, are represented. -/
def Intersections : Prop :=
  ∀ S : Q → Prop, ∃ x : Q, col x = {a | ∀ y, S y → a ∈ col y}

variable (closed : Intersections col)

noncomputable def joinColumn (S : Q → Prop) : Column col :=
  ⟨_, closed S⟩

/-- Join only the selected members of the family lying over its intersection column. -/
noncomputable def classJoin (S : Q → Prop) : fiber col (joinColumn col closed S) :=
  Sup (fun x ↦ S x.val)

theorem classJoin_spec (S : Q → Prop) (y : Q) :
    Below col (classJoin col closed S).val y ↔ ∀ x, S x → Below col x y := by
  let B := joinColumn col closed S
  let j := classJoin col closed S
  have hj : col j.val = B.val := j.property
  have ub (x : Q) (hx : S x) : Below col x j.val := by
    refine ⟨?_, ?_⟩
    · intro a ha
      rw [hj] at ha
      exact ha x hx
    · intro C hxc hjc
      have e : C = B := Subtype.ext (hjc.symm.trans hj)
      subst C
      exact le_sup (fun z : fiber col B ↦ S z.val) (y := ⟨x, hxc⟩) hx
  constructor
  · intro h x hx
    exact (columnOrder col).rel_trans (ub x hx) h
  · intro h
    refine ⟨?_, ?_⟩
    · intro a ha
      rw [hj]
      exact fun x hx ↦ (h x hx).1 ha
    · intro C hjc hyc
      have e : C = B := Subtype.ext (hjc.symm.trans hj)
      subst C
      exact sup_le (fun z : fiber col B ↦ S z.val)
        (fun z hz ↦ (h z.val hz).2 B z.property hyc)

@[instance_reducible] noncomputable def completeLattice : Lean.Order.CompleteLattice Q where
  toPartialOrder := columnOrder col
  has_sup S := ⟨(classJoin col closed S).val, fun y ↦ classJoin_spec col closed S y⟩

theorem sup_eq_classJoin (S : Q → Prop) :
    @Sup Q (completeLattice col closed) S = (classJoin col closed S).val := by
  let := completeLattice col closed
  have hj := classJoin_spec col closed S
  exact rel_antisymm
    (sup_le S ((hj _).mp (columnOrder col).rel_refl)) ((hj _).mpr (fun _ hx ↦ le_sup S hx))

theorem sup_column (S : Q → Prop) :
    col (@Sup Q (completeLattice col closed) S) = {a | ∀ y, S y → a ∈ col y} :=
  (congrArg col (sup_eq_classJoin col closed S)).trans (classJoin col closed S).property

end LimitsChecks.QuotientColumns
