module

public import ScaleChecks.Classical
public import ScaleChecks.Examples

/-! # Underlying ordinary contexts and exact agreement inside a closure fiber -/
@[expose] public section
noncomputable section
namespace ScaleChecks
open CharacterizationsChecks LimitsChecks Lean.Order Lean.Order.PartialOrder
open Lean.Order.CompleteLattice
open scoped Std.Internal.Order
universe u
variable {X U Y V E W Z T : Type u}
variable [Lean.Order.CompleteLattice X] [Lean.Order.CompleteLattice U]
variable [Lean.Order.CompleteLattice Y] [Lean.Order.CompleteLattice V]
variable [Lean.Order.CompleteLattice E] [Lean.Order.CompleteLattice W]
variable [Lean.Order.CompleteLattice Z] [Lean.Order.CompleteLattice T]
variable {I : Context X U} {J : Context Y V} {D : Context E W} {K : Context Z T}
variable {f g : X → Y}

open BondChecks

/-- Extents of the underlying ordinary context are exactly the closed principal ideals. -/
theorem underlying_extent (I : Context X U) (B : X → Prop) :
    (power I.incidence).c B = B ↔ ∃ b, I.c b = b ∧ ∀ x, B x ↔ x ⊑ b := by
  constructor
  · intro h
    exact ⟨_, I.c_closure.idem (Sup B), fun x ↦ (congrFun h x).to_iff.symm.trans (power_c I B x)⟩
  · rintro ⟨b, hb, he⟩
    have hs : Sup B = b := (sup_congr he).trans (sup_principal b)
    funext x
    exact propext ((power_c I B x).trans (by rw [hs, hb]; exact (he x).symm))

/-- Forgetting the two lattice orders recovers ordinary scale measures, on the same functions. -/
theorem underlying (I : Context X U) (J : Context Y V) (f : X → Y) :
    Scale I J f ↔ Classical.PointScale I.incidence J.incidence f := by
  constructor
  · intro h B hB
    obtain ⟨b, hb, e⟩ := (underlying_extent J B).mp hB
    exact (underlying_extent I _).mpr ⟨_, (h b hb).1, fun x ↦
      (e (f x)).trans ((h b hb).2 x)⟩
  · intro h
    apply scale_of_principal
    intro b hb
    exact (underlying_extent I _).mp (h (fun y ↦ y ⊑ b)
      ((underlying_extent J _).mpr ⟨b, hb, fun _ ↦ Iff.rfl⟩))

/-- Inverse images of intersections of threshold tests are computed by meets. -/
theorem meet_tests {A : Type u} (d : A → Y)
    (h : ∀ i, I.c (residual f (d i)) = residual f (d i) ∧
      ∀ x, f x ⊑ d i ↔ x ⊑ residual f (d i)) :
    ∃ b, I.c b = b ∧ ∀ x, f x ⊑ LimitsChecks.iInf d ↔ x ⊑ b := by
  let r := fun i ↦ residual f (d i)
  refine ⟨_, closed_iInf I.c_closure r (fun i ↦ (h i).1), fun x ↦ ⟨?_, ?_⟩⟩
  · exact fun hx ↦ LimitsChecks.le_iInf r fun i ↦
      ((h i).2 x).mp (rel_trans hx (LimitsChecks.iInf_le d i))
  · exact fun hx ↦ LimitsChecks.le_iInf d fun i ↦
      ((h i).2 x).mpr (rel_trans hx (LimitsChecks.iInf_le r i))

/-- Changing the order of a realization leaves the exact identity map invertible
whenever the underlying incidence is unchanged. -/
theorem change_order {S L : Type u}
    (s t : Lean.Order.CompleteLattice S) (u v : Lean.Order.CompleteLattice L)
    (A : @Context S L s u) (B : @Context S L t v)
    (e : @Context.incidence S L s u A = @Context.incidence S L t v B) :
    @Scale S L S L s u t v A B id ∧ @Scale S L S L t v s u B A id :=
  ⟨(@scale_iff_info S L S L s u t v A B id).mpr
    ⟨id, fun x y ↦ (congrFun (congrFun e x) y).to_iff⟩,
   (@scale_iff_info S L S L t v s u B A id).mpr
    ⟨id, fun x y ↦ (congrFun (congrFun e.symm x) y).to_iff⟩⟩

open Comparison.Bundled

/-- The stronger ambient condition can fail even for an existing equalizer. -/
theorem ambient_not_necessary :
    Scale total total (fun _ ↦ True) ∧ HasEq total (fun _ ↦ True) id ∧
    ¬ Ambient (fun _ : Prop ↦ True) id := by
  refine ⟨(scale_iff_info ..).mpr ⟨id, fun _ _ ↦ Iff.rfl⟩,
    (equalizer_iff ..).mpr (fun _ _ ↦ ⟨True, rfl, (total_c _).trans (total_c _).symm⟩), ?_⟩
  intro h
  have e := h (fun _ ↦ False) (fun _ he ↦ he.elim)
  have hn : (bottom : Prop) ⊑ False := bottom_le False
  exact hn (e.mp trivial)

end ScaleChecks
end
