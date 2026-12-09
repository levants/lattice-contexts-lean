module

public import CharacterizationsChecks.Examples
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.Tuple.Basic

/-! # Two incidences for the same addition map (Example 3.19) -/

@[expose] public section

namespace CharacterizationsChecks.AdditionIncidences

abbrev Grid := Fin 3 × Fin 3
abbrev Total := Fin 5

/-- Use the given finite lattice order for the project's complete-lattice interface. -/
noncomputable abbrev finiteLattice (L : Type) [Fintype L] [Lattice L] [BoundedOrder L] :
    Lean.Order.CompleteLattice L where
  rel := (· ≤ ·)
  rel_refl := le_rfl
  rel_trans := le_trans
  rel_antisymm := le_antisymm
  has_sup S := by
    let := Fintype.toCompleteLattice L
    exact ⟨sSup (Set.ofPred S), fun _ ↦ sSup_le_iff⟩

noncomputable scoped instance gridLattice : Lean.Order.CompleteLattice Grid := finiteLattice Grid
noncomputable scoped instance totalLattice : Lean.Order.CompleteLattice Total := finiteLattice Total

/-- Ordinary addition without modular wraparound. -/
def add (x : Grid) : Total := ⟨x.1.val + x.2.val, by have := x.1.isLt; have := x.2.isLt; omega⟩

noncomputable def orderContext (L : Type) [Lean.Order.CompleteLattice L] : Context L (Dual L) :=
  Context.ofGalois Dual.mk Dual.val (fun _ _ ↦ Iff.rfl)

theorem order_no_companion :
    ¬ ∃ g, IsInfomorphism (orderContext Grid) (orderContext Total) add g := by
  rintro ⟨g, hg⟩
  have impossible : ∀ u : Grid, ¬ (∀ x : Grid, x ≤ u ↔ add x ≤ 1) := by decide
  exact impossible (g ⟨1⟩).val (fun x ↦ hg x ⟨1⟩)

theorem residual_one : residual add 1 = ((1,1) : Grid) := by
  apply Lean.Order.PartialOrder.rel_antisymm
  · apply Lean.Order.sup_le
    exact (show ∀ x : Grid, add x ≤ 1 → x ≤ (1,1) by decide)
  · have left : ((1,0) : Grid) ≤ residual add 1 :=
      le_residual (a := (1,0)) (f := add) (b := 1) (show add (1,0) ≤ 1 by decide)
    have right : ((0,1) : Grid) ≤ residual add 1 :=
      le_residual (a := (0,1)) (f := add) (b := 1) (show add (0,1) ≤ 1 by decide)
    exact ⟨left.1, right.2⟩

theorem counit_fails : ¬ add (residual add 1) ≤ 1 := by rw [residual_one]; decide

/-- Greatest disjoint element, computed in each coordinate. -/
def polarGrid (x : Grid) : Grid :=
  (if x.1 = 0 then 2 else 0, if x.2 = 0 then 2 else 0)

def polarTotal (y : Total) : Total := if y = 0 then 4 else 0

noncomputable def gridContext : Context Grid Grid :=
  Context.ofGalois polarGrid polarGrid (show ∀ x u : Grid, u ≤ polarGrid x ↔ x ≤ polarGrid u by
    decide)

noncomputable def totalContext : Context Total Total :=
  Context.ofGalois polarTotal polarTotal (show ∀ y v : Total, v ≤ polarTotal y ↔ y ≤ polarTotal v by
    decide)

theorem grid_incidence : ∀ x u : Grid, gridContext.incidence x u ↔ x ⊓ u = 0 :=
  show ∀ x u : Grid, x ≤ polarGrid u ↔ x ⊓ u = 0 by decide

theorem total_incidence : ∀ y v : Total, totalContext.incidence y v ↔ y ⊓ v = 0 :=
  show ∀ y v : Total, y ≤ polarTotal v ↔ y ⊓ v = 0 by decide

/-- The mask selects exactly the coordinates constrained to vanish. -/
abbrev face (i j : Bool) (x : Grid) : Prop := (i = true → x.1 = 0) ∧ (j = true → x.2 = 0)

theorem zero_face_iff (t : Grid → Total) :
    (∃ g, IsInfomorphism gridContext totalContext t g) ↔
      ∃ i j : Bool, ∀ x, t x = 0 ↔ face i j x := by
  have mask : ∀ x u : Grid, x ≤ polarGrid u ↔
      face (decide (u.1 ≠ 0)) (decide (u.2 ≠ 0)) x := by decide
  have pos : ∀ y v : Total, v ≠ 0 → (y ≤ polarTotal v ↔ y = 0) := by decide
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨_, _, fun x ↦ ((pos (t x) 1 (by decide)).symm.trans (hg x 1).symm).trans
      (mask x (g 1))⟩
  · rintro ⟨i, j, h⟩
    let u : Grid := (if i then 1 else 0, if j then 1 else 0)
    refine ⟨fun v ↦ if v = 0 then 0 else u, ?_⟩
    intro x v
    by_cases hv : v = 0
    · subst v
      change x ≤ polarGrid 0 ↔ t x ≤ polarTotal 0
      exact (show ∀ (a : Grid) (b : Total), a ≤ polarGrid 0 ↔ b ≤ polarTotal 0 by decide) x (t x)
    · simp only [hv, ↓reduceIte]
      have col : ∀ (a b : Bool) (z : Grid),
          z ≤ polarGrid (if a then 1 else 0, if b then 1 else 0) ↔ face a b z := by decide
      exact ((col i j x).trans (h x).symm).trans (pos (t x) v hv).symm

def minimum (x : Grid) : Total := ⟨min x.1.val x.2.val, by have := x.1.isLt; omega⟩

theorem minimum_no_companion : ¬ ∃ g, IsInfomorphism gridContext totalContext minimum g := by
  rw [zero_face_iff]
  decide

def Positive (u : Grid) : Prop := u.1 ≠ 0 ∧ u.2 ≠ 0

instance (u : Grid) : Decidable (Positive u) := inferInstanceAs (Decidable (_ ∧ _))

theorem addition_companions (g : Total → Grid) :
    IsInfomorphism gridContext totalContext add g ↔
      g 0 = 0 ∧ ∀ i : Fin 4, Positive (g i.succ) := by
  have atZero : ∀ u : Grid, (∀ x, x ≤ polarGrid u ↔ add x ≤ polarTotal 0) ↔ u = 0 := by decide
  have atSucc : ∀ (i : Fin 4) (u : Grid),
      (∀ x, x ≤ polarGrid u ↔ add x ≤ polarTotal i.succ) ↔ Positive u := by decide
  constructor
  · exact fun h ↦ ⟨(atZero _).mp (fun x ↦ h x 0), fun i ↦ (atSucc i _).mp (fun x ↦ h x _)⟩
  · rintro ⟨h0, hs⟩ x v
    refine Fin.cases ((atZero _).mpr h0 x) (fun i ↦ (atSucc i _).mpr (hs i) x) v

abbrev Companions := {g : Total → Grid // IsInfomorphism gridContext totalContext add g}

/-- A companion amounts to four independent choices of a strictly positive vector. -/
def companionEquiv : Companions ≃ (Fin 4 → {u : Grid // Positive u}) where
  toFun g i := ⟨g.val i.succ, ((addition_companions _).mp g.property).2 i⟩
  invFun s := ⟨Fin.cons 0 (fun i ↦ (s i).val), (addition_companions _).mpr
    ⟨rfl, fun i ↦ (s i).property⟩⟩
  left_inv g := Subtype.ext <| funext <| Fin.cases ((addition_companions _).mp g.property).1.symm
    (fun _ ↦ rfl)
  right_inv _ := rfl

noncomputable instance : Fintype Companions := Fintype.ofEquiv _ companionEquiv.symm

/-- Cardinality of the actual subtype of infomorphism companions. -/
theorem companion_count : Fintype.card Companions = 256 := by
  let P := {u : Grid // Positive u}
  have hP : Fintype.card P = 4 := by decide
  have count (n : ℕ) : Fintype.card (Fin n → P) = 4 ^ n := by
    induction n with
    | zero => exact Fintype.card_unique
    | succ n ih =>
      rw [Fintype.card_congr (Fin.consEquiv (fun _ : Fin (n+1) ↦ P)).symm,
        Fintype.card_prod, ih, hP, Nat.pow_succ']
  exact (Fintype.card_congr companionEquiv).trans (count 4)

theorem intent_closure (u : Grid) : gridContext.d u = polarGrid (polarGrid u) := by
  unfold Context.d
  rw [gridContext, Context.ofGalois_G, Context.ofGalois_F]

theorem intent_closure_values (u : Grid) :
    gridContext.d u = (if u.1 = 0 then 0 else 2, if u.2 = 0 then 0 else 2) := by
  rw [intent_closure]
  revert u
  decide

theorem extent_closure (x : Grid) : gridContext.c x = polarGrid (polarGrid x) := by
  unfold Context.c
  rw [gridContext, Context.ofGalois_F, Context.ofGalois_G]

theorem total_closure (v : Total) : totalContext.c v = polarTotal (polarTotal v) := by
  unfold Context.c
  rw [totalContext, Context.ofGalois_F, Context.ofGalois_G]

theorem closed_extents (x : Grid) (y : Total) :
    (gridContext.c x = x ↔ (x.1 = 0 ∨ x.1 = 2) ∧ (x.2 = 0 ∨ x.2 = 2)) ∧
    (totalContext.c y = y ↔ y = 0 ∨ y = 4) := by
  rw [extent_closure, total_closure]
  revert x y
  decide

def normal (v : Total) : Grid := if v = 0 then 0 else (2,2)

theorem canonical_companion (v : Total) : companion gridContext totalContext add v = normal v := by
  have h := (addition_companions normal).mpr (by decide)
  rw [companion_eq_normalization h, intent_closure]
  revert v
  decide

theorem unique_normalized_companion :
    ∃! g, IsInfomorphism gridContext totalContext add g ∧ ∀ v, gridContext.d (g v) = g v := by
  refine ⟨normal, ⟨(addition_companions normal).mpr (by decide), ?_⟩, ?_⟩
  · intro v
    rw [intent_closure]
    exact (show ∀ w : Total, polarGrid (polarGrid (normal w)) = normal w by decide) v
  · rintro g ⟨hg, hfixed⟩
    funext v
    exact ((companion_eq_normalization hg v).trans (hfixed v)).symm.trans (canonical_companion v)

theorem induced_extent (x : Grid) : totalContext.c (add x) = if x = 0 then 0 else 4 := by
  rw [total_closure]
  revert x
  decide

/-- Coordinate maximum, viewed in the same target chain as addition. -/
def maximum (x : Grid) : Total := ⟨max x.1.val x.2.val, by
  have := x.1.isLt
  have := x.2.isLt
  omega⟩

theorem maximum_preserves_joins : PreservesJoins maximum := by
  let bound (y : Total) : Fin 3 := ⟨min y.val 2, by omega⟩
  apply adjunction_preservesJoins (h := fun y ↦ (bound y, bound y))
  exact (show ∀ (x : Grid) (y : Total), maximum x ≤ y ↔ x ≤ (bound y, bound y) by decide)

theorem maximum_same_companions (g : Total → Grid) :
    IsInfomorphism gridContext totalContext maximum g ↔
      IsInfomorphism gridContext totalContext add g := by
  have same : ∀ (x : Grid) (v : Total), maximum x ≤ polarTotal v ↔ add x ≤ polarTotal v := by
    decide
  exact ⟨fun h x v ↦ (h x v).trans (same x v), fun h x v ↦ (h x v).trans (same x v).symm⟩

end CharacterizationsChecks.AdditionIncidences
