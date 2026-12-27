module

public import ScaleChecks.SmallColimits

/-! # Preservation of arbitrary existing colimits by the induced-bond functor -/
@[expose] public section
noncomputable section
namespace ScaleChecks.BondColimits
open CharacterizationsChecks BondChecks Comparison Coproduct
open scoped Std.Internal.Order
universe u
variable {ι : Type u} {X U : ι → Type u}
variable [∀ i, Lean.Order.CompleteLattice (X i)] [∀ i, Lean.Order.CompleteLattice (U i)]
variable {Y V : Type u} [Lean.Order.CompleteLattice Y] [Lean.Order.CompleteLattice V]
variable {I : ∀ i, Context (X i) (U i)} {J : Context Y V} {E : ι → ι → Type u}
variable (d : ∀ ⦃i j⦄, E i j → Arrow (I i) (I j)) (s : ∀ i, Arrow (I i) J)

/-- Cocone and exact universal property in the original contexts. -/
def Universal : Prop :=
  (∀ ⦃i j⦄ (e : E i j), compose (s j) (d e) = s i) ∧
  ∀ {Z W : Type u} [Lean.Order.CompleteLattice Z] [Lean.Order.CompleteLattice W]
    (K : Context Z W) (a : ∀ i, Arrow (I i) K),
    (∀ ⦃i j⦄ (e : E i j), compose (a j) (d e) = a i) →
    ∃! m : Arrow J K, ∀ i, compose m (s i) = a i

/-- No object outside the leg images can occur at a colimit vertex. -/
theorem covered (c : Universal d s) (y : Y) : ∃ i x, (s i).val x = y := by
  by_contra h
  let a : ∀ i, Arrow (I i) total.{u} :=
    fun i ↦ ⟨fun _ _ ↦ False, to_total (I i) _⟩
  let f : Arrow J total.{u} := ⟨fun z _ ↦ z = y, to_total J _⟩
  let g : Arrow J total.{u} := ⟨fun _ _ ↦ False, to_total J _⟩
  have eq : f = g := (c.2 total a (fun _ _ _ ↦ Subtype.ext rfl)).unique
    (fun i ↦ Subtype.ext (funext fun x ↦ funext fun _ ↦
      propext ⟨fun e ↦ h ⟨i, x, e⟩, False.elim⟩)) (fun _ ↦ Subtype.ext rfl)
  exact (congrFun (congrFun (congrArg Subtype.val eq) y) PUnit.unit).mp rfl

/-- Section 9. The actual bond cocone, with its unique mediating bond. -/
theorem preserves (c : Universal d s) :
    (∀ ⦃i j⦄ (e : E i j), Bond.comp (toBond (s j)) (toBond (d e)) = toBond (s i)) ∧
    ∀ {Z W : Type u} [Lean.Order.CompleteLattice Z] [Lean.Order.CompleteLattice W]
      (K : Context Z W) (R : ∀ i, Bond (I i) K),
      (∀ ⦃i j⦄ (e : E i j), Bond.comp (R j) (toBond (d e)) = R i) →
      ∃! B : Bond J K, ∀ i, Bond.comp B (toBond (s i)) = R i := by
  refine ⟨fun i j e ↦ (toBond_comp _ _).symm.trans (congrArg toBond (c.1 e)), ?_⟩
  intro Z W _ _ K R hR
  let a := fun i ↦ forget (R i).representative
  have ha (i) : toBond (a i) = R i := toBond_full _
  have h : ∀ ⦃i j⦄ (e : E i j), compose (a j) (d e) = a i := by
    intro i j e
    have b : toBond (compose (a j) (d e)) = toBond (a i) := by
      rw [toBond_comp, ha, ha, hR e]
    apply Subtype.ext
    funext x
    have eq := congrFun ((toBond_kernel ..).mp b) x
    exact (K.GFG _).symm.trans (eq.trans (K.GFG _))
  obtain ⟨m, hm, _⟩ := c.2 K a h
  have z i : Bond.comp (toBond m) (toBond (s i)) = R i := by
    rw [← toBond_comp, hm, ha]
  refine ⟨toBond m, z, fun B hB ↦ ?_⟩
  let t := forget B.representative
  have ht : toBond t = B := toBond_full _
  rw [← ht, toBond_kernel]
  funext y
  obtain ⟨i, x, rfl⟩ := covered d s c y
  have e : toBond (compose t (s i)) = toBond (compose m (s i)) := by
    rw [toBond_comp, toBond_comp, ht, hB, z]
  exact congrFun ((toBond_kernel ..).mp e) x

end ScaleChecks.BondColimits
