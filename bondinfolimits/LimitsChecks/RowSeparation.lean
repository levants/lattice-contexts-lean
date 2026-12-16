module
public import LimitsChecks.EqualizerCriterion
public import LimitsChecks.EqualizerNonpreservation
public import LimitsChecks.Canonical

/-! # Row separation, canonical representatives and free tests -/
@[expose] public section
noncomputable section
universe u
namespace LimitsChecks.Boundary
open CharacterizationsChecks BondChecks BondChecks.Categorical CategoryTheory
open Lean.Order Lean.Order.PartialOrder
open scoped Std.Internal.Order

variable {K L : FunctionalContext.{u}}

/-- An arbitrary component preserves the row of the join, including bottom. -/
theorem sameRow (f : K ⟶ L) (S : K.original.objects → Prop) :
    L.original.context.F (f.obj (Sup S)) =
      L.original.context.F (Sup (image f.obj S)) := by
  apply sup_congr
  intro v
  rw [UnrestrictedEqualizers.arrow_rows f S v]
  refine ⟨fun h ↦ L.original.context.join_left _ _ ?_, fun h a ha ↦
    L.original.context.lower_left (le_sup _ ⟨a, ha, rfl⟩) h⟩
  rintro _ ⟨a, ha, rfl⟩
  exact h a ha

/-- At a separated target the object component preserves joins. -/
theorem forced (f : K ⟶ L) (inj : Function.Injective L.original.context.F) :
    PreservesJoins f.obj := fun S ↦ inj (sameRow f S)

/-- Transposition on unrestricted contexts. -/
abbrev flipObj (K : FunctionalContext.{u}) : FunctionalContext.{u} :=
  ⟨transposeObject K.original⟩

/-- At a column-separated source the attribute component preserves joins. -/
theorem forcedAttr (f : K ⟶ L) (inj : Function.Injective K.original.context.G) :
    PreservesJoins f.attr :=
  forced (K := flipObj L) (L := flipObj K) f.transpose inj

/-- A normalized component is join preserving exactly when its range is join closed. -/
theorem rangeTest (f : K ⟶ L) (closed : ∀ x, L.original.context.c (f.obj x) = f.obj x) :
    PreservesJoins f.obj ↔ ∀ S, Sup (image f.obj S) ∈ Set.range f.obj := by
  constructor
  · exact fun h S ↦ ⟨_, h S⟩
  · intro h S
    obtain ⟨x, hx⟩ := h S
    have e := sameRow f S
    rw [← hx] at e ⊢
    exact (closed _).symm.trans ((congrArg L.original.context.G e).trans (closed x))

/-- Apply the range criterion to both components of a canonical representative. -/
theorem canonicalTest (R : Bond K.original.context L.original.context) :
    (PreservesJoins R.representative.obj ∧ PreservesJoins R.representative.attr) ↔
    (∀ S, Sup (image R.representative.obj S) ∈ Set.range R.representative.obj) ∧
    (∀ S, Sup (image R.representative.attr S) ∈ Set.range R.representative.attr) :=
  and_congr (rangeTest (K := K) (L := L) R.representative R.representative_normalized.1)
    (rangeTest (K := flipObj L) (L := flipObj K) R.representative.transpose
      R.representative_normalized.2)

/-- Canonical context on the powerset of a possibly empty type. -/
def free (T : Type u) : FunctionalContext.{u} := ⟨ofContext (canonical (T → Prop))⟩

/-- Both derivations of the free test are injective. -/
theorem separated (T : Type u) :
    Function.Injective (free T).original.context.F ∧
    Function.Injective (free T).original.context.G := by
  constructor
  · intro x y h
    exact (canonical_c x).symm.trans ((congrArg (canonical (T → Prop)).G h).trans (canonical_c y))
  · intro x y h
    exact (canonical_d x).symm.trans ((congrArg (canonical (T → Prop)).F h).trans (canonical_d y))

variable {T : Type u}

/-- A family extends to a pair of join-preserving maps out of the free test. -/
def extend (a : T → K.original.objects) : free T ⟶ K where
  obj B := Sup (image a B)
  attr v := ⟨fun i ↦ K.original.context.incidence (a i) v⟩
  law := by
    intro B v
    change (∀ i, B i → K.original.context.incidence (a i) v) ↔ _
    refine ⟨fun h ↦ K.original.context.join_left _ _ ?_, fun h i hi ↦
      K.original.context.lower_left (le_sup _ ⟨i, hi, rfl⟩) h⟩
    rintro _ ⟨i, hi, rfl⟩
    exact h i hi

/-- The object extension is left adjoint to testing the individual bounds. -/
theorem extendJoins (a : T → K.original.objects) :
    PreservesJoins (extend (K := K) a).obj := by
  apply adjunction_preservesJoins (h := fun y i ↦ a i ⊑ y)
  intro B y
  refine ⟨fun h i hi ↦ rel_trans (le_sup _ ⟨i, hi, rfl⟩) h, fun h ↦ sup_le _ ?_⟩
  rintro _ ⟨i, hi, rfl⟩
  exact h i hi

/-- Computing a singleton recovers the specified value. -/
theorem extendOne (a : T → K.original.objects) (i : T) :
    (extend (K := K) a).obj (fun j ↦ j = i) = a i := by
  refine rel_antisymm (sup_le _ ?_) (le_sup _ ⟨i, rfl, rfl⟩)
  rintro _ ⟨j, rfl, rfl⟩
  exact rel_refl

end LimitsChecks.Boundary
end
