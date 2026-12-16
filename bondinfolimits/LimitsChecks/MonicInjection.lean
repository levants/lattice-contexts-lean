module

public import LimitsChecks.Categorical
public import Mathlib.Logic.Equiv.Set

/-! # Object components of monic infomorphisms

Formalization of the argument in `sections/monic-injection.tex`. The two-point
probe is the powerset context of the empty relation between singletons. This realizes
the same probe in every universe of the unrestricted category.
-/

@[expose] public section
noncomputable section
universe u
namespace LimitsChecks.MonicInjection

open CharacterizationsChecks BondChecks BondChecks.Categorical CategoryTheory CategoryTheory.Limits
open Lean.Order Lean.Order.PartialOrder
open scoped Std.Internal.Order

def probe : FunctionalContext.{u} :=
  ⟨ofContext (power (fun (_ _ : PUnit.{u+1}) ↦ False))⟩

variable {K L : FunctionalContext.{u}}

/-- The positive probe object goes to the chosen object, the negative one to bottom. -/
def point (a : K.original.objects) : probe ⟶ K := by
  classical
  refine {
    obj := fun s ↦ if s PUnit.unit then a else Sup (fun _ ↦ False)
    attr := fun w _ ↦ ¬ K.original.context.incidence a w
    law := ?_ }
  intro s w
  change (∀ i, s i → ∀ _ : PUnit, ¬ K.original.context.incidence a w → False) ↔
    K.original.context.incidence (if s PUnit.unit then a else _) w
  by_cases hs : s PUnit.unit
  · simp [hs]
  · simp only [ite_eq_right hs]
    exact ⟨fun _ ↦ K.original.context.join_left _ _ (fun _ hf ↦ hf.elim),
      fun _ i hi ↦ (hs (Subsingleton.elim i PUnit.unit ▸ hi)).elim⟩

/-- Left cancellation in LTInfo forces the object function to be injective. -/
theorem obj_injective (m : K ⟶ L) [Mono m] : Function.Injective m.obj := by
  classical
  intro a b hab
  have composites : point a ≫ m = point b ≫ m := by
    apply Info.ext
    · funext s
      change m.obj (if s PUnit.unit then a else _) = m.obj (if s PUnit.unit then b else _)
      split <;> first | exact hab | rfl
    · funext t i
      change (¬ K.original.context.incidence a (m.attr t)) =
        (¬ K.original.context.incidence b (m.attr t))
      rw [m.law, m.law, hab]
  have equal := (cancel_mono m).mp composites
  have atTop := congrArg (fun k : probe ⟶ K ↦ k.obj (fun _ ↦ True)) equal
  simpa [point] using atTop

/-- Transport the order along a bijection to the underlying image set. -/
@[instance_reducible] def transportedLattice {X Y : Type u} [Lean.Order.CompleteLattice X]
    (e : X ≃ Y) : Lean.Order.CompleteLattice Y where
  rel a b := e.symm a ⊑ e.symm b
  rel_refl := rel_refl
  rel_trans := rel_trans
  rel_antisymm h k := e.symm.injective (rel_antisymm h k)
  has_sup S := by
    refine ⟨e (Sup (fun x ↦ S (e x))), fun b ↦ ?_⟩
    change (e.symm (e _) ⊑ e.symm b) ↔ ∀ y, S y → e.symm y ⊑ e.symm b
    rw [e.symm_apply_apply, Lean.Order.CompleteLattice.sup_spec]
    constructor
    · intro h y hy
      exact h (e.symm y) (by simpa using hy)
    · intro h x hx
      simpa using h (e x) hx

variable (m : K ⟶ L) [Mono m]

abbrev rangeEquiv := Equiv.ofInjective m.obj (obj_injective m)

/-- The range carries the transported lattice and the original attribute carrier. -/
def imageObject : FunctionalContext.{u} := by
  let e := rangeEquiv m
  letI := transportedLattice e
  let I := K.original.context
  refine ⟨ofContext (Context.ofGalois (fun y ↦ I.F (e.symm y)) (fun w ↦ e (I.G w)) ?_)⟩
  intro y w
  change (w ⊑ I.F (e.symm y)) ↔ e.symm y ⊑ e.symm (e (I.G w))
  rw [e.symm_apply_apply, ← I.incidence_iff_le_F, ← I.incidence_iff_le_G]

theorem image_order (a b : K.original.objects) :
    (imageObject m).original.objectLattice.rel (rangeEquiv m a) (rangeEquiv m b) ↔ a ⊑ b := by
  change ((rangeEquiv m).symm (rangeEquiv m a) ⊑ (rangeEquiv m).symm (rangeEquiv m b)) ↔ _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem image_incidence (y : Set.range m.obj) (w : K.original.attributes) :
    (imageObject m).original.context.incidence y w ↔
      K.original.context.incidence ((rangeEquiv m).symm y) w := by
  change ((rangeEquiv m).symm y ⊑ (rangeEquiv m).symm (rangeEquiv m _)) ↔ _
  rw [Equiv.symm_apply_apply, K.original.context.incidence_iff_le_G]

def imageIso : K ≅ imageObject m where
  hom := {
    obj := rangeEquiv m
    attr := id
    law := fun a w ↦ by
      change K.original.context.incidence a w ↔ _
      simpa only [Equiv.symm_apply_apply] using
        (image_incidence m (rangeEquiv m a) w).symm }
  inv := {
    obj := (rangeEquiv m).symm
    attr := id
    law := image_incidence m }
  hom_inv_id := Info.ext (funext (rangeEquiv m).symm_apply_apply) rfl
  inv_hom_id := Info.ext (funext (rangeEquiv m).apply_symm_apply) rfl

def inclusion : imageObject m ⟶ L where
  obj := Subtype.val
  attr := m.attr
  law := fun y w ↦ by
    have hy := Equiv.apply_ofInjective_symm (obj_injective m) y
    exact (image_incidence m y (m.attr w)).trans ((m.law _ w).trans (hy ▸ Iff.rfl))

theorem image_factorization : (imageIso m).hom ≫ inclusion m = m := Info.ext rfl rfl

/-- The equalizing equation alone gives the asserted inclusion for every fork. -/
theorem fork_range_subset {X Y : FunctionalContext.{u}} {f h : X ⟶ Y} (s : Fork f h) :
    Set.range s.ι.obj ⊆ {a | f.obj a = h.obj a} := by
  rintro _ ⟨x, rfl⟩
  exact congrArg (fun k : s.pt ⟶ Y ↦ k.obj x) s.condition

/-- Total incidence on a chain of two truth values and on the Boolean square. -/
abbrev chain : FunctionalContext := ⟨ofContext (totalContext (A := Prop) (B := Unit))⟩
abbrev square : FunctionalContext := ⟨ofContext (totalContext (A := Prop × Prop) (B := Unit))⟩

def atomMap : chain ⟶ square where
  obj p := (¬p, p)
  attr := id
  law _ _ := Iff.rfl

theorem atomMap_mono : Mono atomMap where
  right_cancellation := by
    intro Z f h e
    apply Info.ext
    · exact funext (fun z ↦ congrArg (fun k : Z ⟶ square ↦ (k.obj z).2) e)
    · exact funext (fun t ↦ congrArg (fun k : Z ⟶ square ↦ k.attr t) e)

/-- The ambient join of the two image points is outside the image. -/
theorem atom_join_outside :
    Sup (fun y ↦ y = atomMap.obj False ∨ y = atomMap.obj True) ∉ Set.range atomMap.obj := by
  let S (y : Prop × Prop) := y = atomMap.obj False ∨ y = atomMap.obj True
  have lo : atomMap.obj False ⊑ Sup S := le_sup S (Or.inl rfl)
  have hi : atomMap.obj True ⊑ Sup S := le_sup S (Or.inr rfl)
  rintro ⟨p, hp⟩
  change atomMap.obj p = Sup S at hp
  have hn : ¬p := (congrArg Prod.fst hp).mpr (lo.1 id)
  exact hn ((congrArg Prod.snd hp).mpr (hi.2 trivial))

end LimitsChecks.MonicInjection
end
