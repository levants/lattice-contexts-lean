module

public import LimitsChecks.FunctionalEqualizers

/-! # A parallel pair from a two-element chain to a three-element chain
Truth values ordered by implication model the two-element chain. In both contexts
the positive attribute is incident only with the bottom object.
-/

@[expose] public section
namespace LimitsChecks.EqualizerChain
open CharacterizationsChecks BondChecks BondChecks.Categorical LimitsChecks.Categorical
open CategoryTheory Lean.Order Lean.Order.PartialOrder
open scoped Std.Internal.Order

def sourceContext : Context Prop Prop :=
  Context.ofGalois Not Not (fun _ _ ↦ ⟨fun h x t ↦ h t x, fun h t x ↦ h x t⟩)

theorem source_closed (x : Prop) : sourceContext.c x = x := by
  change sourceContext.G (sourceContext.F x) = x
  rw [show sourceContext.F x = ¬x from Context.ofGalois_F ..]
  exact (Context.ofGalois_G ..).trans (propext Classical.not_not)

noncomputable def targetContext : Context Three Prop := by
  classical
  refine Context.ofGalois (fun y ↦ y = Three.lo)
    (fun t ↦ if t then Three.lo else Three.hi) ?_
  intro y t
  change (t → y = Three.lo) ↔ Three.le y _
  by_cases ht : t <;> cases y <;> simp [ht, Three.le]

abbrev source : LimitsChecks.Categorical.JoinContext := ⟨ofContext sourceContext⟩
noncomputable abbrev target : LimitsChecks.Categorical.JoinContext := ⟨ofContext targetContext⟩

/-- The join map from two sending its positive element to a specified chain element. -/
noncomputable def fromTwo (y : Three) (x : Prop) : Three := by
  classical
  exact if x then y else Three.lo

theorem fromTwo_joins (y : Three) : PreservesJoins (fromTwo y) := by
  classical
  apply adjunction_preservesJoins (h := fun z ↦ Three.le y z)
  intro x z
  change Three.le (fromTwo y x) z ↔ (x → Three.le y z)
  by_cases hx : x <;> simp [fromTwo, hx, Three.le]

theorem arrow_law (y : Three) (hy : y ≠ Three.lo) :
    IsInfomorphism sourceContext targetContext (fromTwo y) id := by
  intro x t
  change (x → ¬t) ↔ targetContext.incidence (fromTwo y x) t
  rw [targetContext.incidence_iff_le_F]
  change (x → ¬t) ↔ (t → targetContext.F (fromTwo y x))
  rw [show targetContext.F (fromTwo y x) = (fromTwo y x = Three.lo) from Context.ofGalois_F ..]
  by_cases hx : x <;> simp [fromTwo, hx, hy]

noncomputable def arrow (y : Three) (hy : y ≠ Three.lo) : source ⟶ target where
  hom := ⟨fromTwo y, id, arrow_law y hy⟩
  obj_joins := fromTwo_joins y
  attr_joins := Revision.preservesJoins_id

noncomputable abbrev first : source ⟶ target := arrow Three.mid (by decide)
noncomputable abbrev second : source ⟶ target := arrow Three.hi (by decide)

/-- The two target points have indistinguishable rows; both attribute maps are identities. -/
theorem induced_equal : first.hom.induced = second.hom.induced := by
  apply Bond.ext
  intro x t
  rw [Info.induced_incidence, Info.induced_incidence]
  exact (first.hom.law x t).symm.trans (second.hom.law x t)

theorem equalizing_iff (x : Prop) : first.hom.obj x = second.hom.obj x ↔ ¬x := by
  change fromTwo Three.mid x = fromTwo Three.hi x ↔ ¬x
  by_cases hx : x <;> simp [fromTwo, hx]

/-- The missing positive source row distinguishes the two equalizer constructions. -/
theorem separation_witness :
    ∃ x t, ¬source.original.context.incidence x t ∧
      ∀ z, first.hom.obj z = second.hom.obj z → source.original.context.incidence z t :=
  ⟨True, True, fun h ↦ h trivial trivial, fun z hz h _ ↦ (equalizing_iff z).mp hz h⟩

end LimitsChecks.EqualizerChain
