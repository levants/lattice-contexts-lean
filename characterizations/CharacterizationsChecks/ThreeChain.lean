module

public import CharacterizationsChecks.AdditionIncidences

/-! # The three-element nonfaithfulness witness of Example 4.2 -/

@[expose] public section

namespace CharacterizationsChecks.ThreeChain

abbrev Chain := Fin 3

noncomputable local instance : Lean.Order.CompleteLattice Chain :=
  AdditionIncidences.finiteLattice Chain

def polar (x : Chain) : Chain := if x = 0 then 2 else 0

noncomputable def context : Context Chain Chain :=
  Context.ofGalois polar polar (show ∀ x u, u ≤ polar x ↔ x ≤ polar u by decide)

theorem incidence (x u : Chain) : context.incidence x u ↔ x = 0 ∨ u = 0 :=
  (show ∀ x u : Chain, x ≤ polar u ↔ x = 0 ∨ u = 0 by decide) x u

theorem closure_table (x : Chain) : context.c x = if x = 0 then 0 else 2 := by
  unfold Context.c
  rw [context, Context.ofGalois_F, Context.ofGalois_G]
  revert x
  decide

noncomputable def closeObjects : Hom context context :=
  ⟨context.c, id, fun x t ↦ (context.close_left x t).symm⟩

theorem distinct_arrows_same_closed_action :
    closeObjects ≠ Hom.id context ∧ Hom.map closeObjects = Hom.map (Hom.id context) := by
  constructor
  · intro h
    have he := congrArg (fun a : Hom context context ↦ a.obj 1) h
    change context.c 1 = 1 at he
    rw [closure_table] at he
    contradiction
  · exact (Hom.equivalent_iff_map_eq _ _).mp ⟨context.c_closure.idem, fun _ ↦ rfl⟩

end CharacterizationsChecks.ThreeChain
