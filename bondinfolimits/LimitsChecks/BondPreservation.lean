module
public import LimitsChecks.WideEqualizers

/-! # Preservation of all equalizers at a fixed target -/
@[expose] public section
noncomputable section
universe u
namespace LimitsChecks.Boundary
open CharacterizationsChecks BondChecks CategoryTheory
open BondChecks.Categorical hiding JoinContext
open Lean.Order Lean.Order.PartialOrder
open scoped Std.Internal.Order

variable {K L : FunctionalContext.{u}}
open LimitsChecks.Categorical CategoryTheory.Limits

variable {X Y : JoinContext.{u}} (f h : X ⟶ Y)

/-- The image of a bond into the functional equalizer restricts back to the same bond. -/
theorem recover {Z : LatticeContext.{u}} (B : Z ⟶ (joinEqualizerObject f h).original)
    (x : Z.objects) (w : attributeCarrier f.attr_joins h.attr_joins) :
    (Bond.comp (joinEqualizerι f h).hom.induced B).rel.incidence x w.val ↔
      B.rel.incidence x w := by
  rw [Bond.comp_incidence, Info.induced_incidence]
  change (joinEqualizerContext f h).incidence ((joinEqualizerContext f h).G (B.rel.F x)) w ↔ _
  exact ((joinEqualizerContext f h).incidence_iff_le_F _ _).trans
    ((Iff.of_eq (congrArg (fun t ↦ w ⊑ t) (B.row_closed x))).trans
      (B.rel.incidence_iff_le_F x w).symm)

/-- A separated target turns the equalizing bond equation into equality at each closed image. -/
theorem objectEq (inj : Function.Injective Y.original.context.F) {Z : LatticeContext.{u}}
    (P : Z ⟶ X.original) (eq : P ≫ joinInducedBond.map f = P ≫ joinInducedBond.map h)
    (x : Z.objects) :
    f.hom.obj (P.representative.obj x) = h.hom.obj (P.representative.obj x) := by
  apply inj
  change Bond.comp f.hom.induced P = Bond.comp h.hom.induced P at eq
  have e := congrArg (fun R : Bond Z.context Y.original.context ↦ R.rel.F x) eq
  rw [Bond.comp_F, Bond.comp_F, Info.induced_F, Info.induced_F] at e
  exact e

/-- Corestrict the canonical object function and restrict its attribute function. -/
def bondLift (inj : Function.Injective Y.original.context.F) {Z : LatticeContext.{u}}
    (P : Z ⟶ X.original) (eq : P ≫ joinInducedBond.map f = P ≫ joinInducedBond.map h) :
    Info Z.context (joinEqualizerContext f h) where
  obj x := ⟨P.representative.obj x, objectEq f h inj P eq x⟩
  attr w := P.representative.attr w.val
  law x w := P.representative.law x w.val

/-- Composition restores the original row at every source object. -/
theorem bondFac (inj : Function.Injective Y.original.context.F) {Z : LatticeContext.{u}}
    (P : Z ⟶ X.original) (eq : P ≫ joinInducedBond.map f = P ≫ joinInducedBond.map h) :
    Bond.comp (joinEqualizerι f h).hom.induced (bondLift f h inj P eq).induced = P := by
  refine (Info.induced_comp (joinEqualizerι f h).hom (bondLift f h inj P eq)).symm.trans ?_
  apply Bond.ext
  intro x t
  rw [Info.induced_incidence]
  change X.original.context.incidence (X.original.context.G (P.rel.F x)) t ↔ _
  rw [Context.incidence_iff_le_F, P.rel.incidence_iff_le_F]
  exact Iff.of_eq (congrArg (fun r ↦ t ⊑ r) (P.row_closed x))

/-- The image fork is limiting, in Mathlib's preservation sense. -/
theorem preserves (inj : Function.Injective Y.original.context.F) :
    PreservesLimit (parallelPair f h) joinInducedBond := by
  apply preservesLimit_of_preserves_limit_cone (joinEqualizerIsLimit f h)
  refine (isLimitMapConeForkEquiv joinInducedBond (joinEqualizerFork f h).condition).symm ?_
  refine Fork.IsLimit.mk _ (fun s ↦ (bondLift f h inj s.ι s.condition).induced)
    (fun s ↦ bondFac f h inj s.ι s.condition) ?_
  intro s m hm
  apply Bond.ext
  intro x w
  have e : Bond.comp (joinEqualizerι f h).hom.induced m =
      Bond.comp (joinEqualizerι f h).hom.induced (bondLift f h inj s.ι s.condition).induced :=
    Eq.trans hm (bondFac f h inj s.ι s.condition).symm
  exact (recover f h m x w).symm.trans ((Iff.of_eq (congrArg
    (fun B : s.pt ⟶ X.original ↦ B.rel.incidence x w.val) e)).trans
    (recover f h (bondLift f h inj s.ι s.condition).induced x w))

/-- All pairs into this target are tested, in the two-sided subcategory. -/
def PreservesAt (L : FunctionalContext.{u}) : Prop :=
  ∀ (Z : JoinContext.{u}) (a b : Z ⟶ (⟨L.original⟩ : JoinContext)),
    PreservesLimit (parallelPair a b) joinInducedBond

/-- The one-generator free test realizes the two-point obstruction. -/
theorem preservationIff (L : FunctionalContext.{u}) :
    PreservesAt L ↔ Function.Injective L.original.context.F := by
  refine ⟨?_, fun inj _ a b ↦ preserves a b inj⟩
  intro H y z he
  by_contra hn
  let U := PUnit.{u+1}
  let A : JoinContext := ⟨(free U).original⟩
  let B : JoinContext := ⟨L.original⟩
  let k (w : L.original.objects) : A ⟶ B :=
    ⟨extend (K := L) (fun _ : U ↦ w), (baseExtend (K := L) (fun _ : U ↦ w)).1,
      (baseExtend (K := L) (fun _ : U ↦ w)).2⟩
  refine notPreservesEqualizerOfWitness (k y) (k z) ?_ ?_ (H A (k y) (k z))
  · have ha : (k y).hom.attr = (k z).hom.attr := by
      funext v
      apply congrArg Dual.mk
      funext i
      apply propext
      change L.original.context.incidence y v ↔ L.original.context.incidence z v
      rw [Context.incidence_iff_le_F, he, Context.incidence_iff_le_F]
    apply Bond.ext
    intro x v
    rw [Info.induced_incidence, Info.induced_incidence, ← (k y).hom.law, ← (k z).hom.law, ha]
  · refine ⟨fun _ ↦ True, ⟨fun _ ↦ False⟩, fun h ↦ h PUnit.unit trivial, ?_⟩
    intro x hx i hi
    have e : x = (fun j ↦ j = i) := by
      funext j
      have ej := Subsingleton.elim j i
      rw [ej]
      exact propext ⟨fun _ ↦ rfl, fun _ ↦ hi⟩
    rw [e] at hx
    exact hn ((extendOne (K := L) (fun _ : U ↦ y) i).symm.trans
      (hx.trans (extendOne (K := L) (fun _ : U ↦ z) i)))

end LimitsChecks.Boundary
end
