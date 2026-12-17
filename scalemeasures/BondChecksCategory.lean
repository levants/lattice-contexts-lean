module

public import BondChecksClassical
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Bundled bond, classical, functional, and power-context categories

These are Mathlib categories and functors. Their laws are proved from the incidence
constructions, not postulated. The complete file records explicit units and counits.
-/

@[expose] public section

universe u
namespace BondChecks.Categorical
open CharacterizationsChecks CategoryTheory
open scoped Std.Internal.Order

/-- A complete-lattice context with the chosen carrier structures retained. -/
structure LatticeContext where
  objects : Type u
  attributes : Type u
  objectLattice : Lean.Order.CompleteLattice objects
  attributeLattice : Lean.Order.CompleteLattice attributes
  context : @Context objects attributes objectLattice attributeLattice

attribute [instance] LatticeContext.objectLattice LatticeContext.attributeLattice

noncomputable instance : Category LatticeContext.{u} where
  Hom C D := Bond C.context D.context
  id C := Bond.id C.context
  comp a b := Bond.comp b a
  id_comp := Bond.comp_id
  comp_id := Bond.id_comp
  assoc a b c := Bond.assoc a b c

def ofContext {X U : Type u} [Lean.Order.CompleteLattice X] [Lean.Order.CompleteLattice U]
    (I : Context X U) : LatticeContext.{u} := ⟨X, U, inferInstance, inferInstance, I⟩

/-- Ordinary contexts retain arbitrary point sets, including empty sets. -/
structure ClassicalContext where
  objects : Type u
  attributes : Type u
  incidence : objects → attributes → Prop

noncomputable instance : Category ClassicalContext.{u} where
  Hom C D := ClassicalBond C.incidence D.incidence
  id C := ClassicalBond.id C.incidence
  comp a b := ClassicalBond.comp b a
  id_comp := ClassicalBond.comp_id
  comp_id := ClassicalBond.id_comp
  assoc a b c := ClassicalBond.assoc a b c

def underlyingObject (C : LatticeContext.{u}) : ClassicalContext.{u} :=
  ⟨C.objects, C.attributes, C.context.incidence⟩

def powerObject (K : ClassicalContext.{u}) : LatticeContext.{u} := ofContext (power K.incidence)

noncomputable def restore {C D : LatticeContext.{u}}
    (R : ClassicalBond C.context.incidence D.context.incidence) : Bond C.context D.context :=
  bondOfClassical C.context D.context R.rel
    (fun a t ↦ by
      have h := R.row_closed a
      rw [raw_d] at h
      exact (congrArg (fun S ↦ S t) h).to_iff)
    (fun t a ↦ by
      have h := R.col_closed t
      rw [raw_c] at h
      exact (congrArg (fun S ↦ S a) h).to_iff)

theorem restore_incidence {C D : LatticeContext.{u}}
    (R : ClassicalBond C.context.incidence D.context.incidence) (a : C.objects) (t : D.attributes) :
    (restore R).rel.incidence a t ↔ R.rel a t := bondOfClassical_incidence ..

theorem underlying_restore {C D : LatticeContext.{u}}
    (R : ClassicalBond C.context.incidence D.context.incidence) : underlyingBond (restore R) = R :=
  ClassicalBond.ext (restore_incidence R)

theorem restore_underlying {C D : LatticeContext.{u}} (R : Bond C.context D.context) :
    restore (underlyingBond R) = R := Bond.ext (restore_incidence (underlyingBond R))

/-- The underlying functor is the same relation on every hom-set. -/
noncomputable def underlying : LatticeContext.{u} ⥤ ClassicalContext.{u} where
  obj := underlyingObject
  map := underlyingBond
  map_id C :=
    ClassicalBond.ext (fun a t ↦ (ClassicalBond.id_incidence C.context.incidence a t).symm)
  map_comp R Q := by
    apply ClassicalBond.ext
    intro a t
    exact (classical_composition R Q a t).symm.trans
      (ClassicalBond.comp_incidence (underlyingBond Q) (underlyingBond R) a t).symm

noncomputable def underlyingFullyFaithful : underlying.{u}.FullyFaithful where
  preimage := restore
  map_preimage := underlying_restore
  preimage_map := restore_underlying

noncomputable instance : underlying.{u}.Full := underlyingFullyFaithful.full
instance : underlying.{u}.Faithful := underlyingFullyFaithful.faithful

/-- Classical realization by the rectangle lift. -/
noncomputable def classicalPower : ClassicalContext.{u} ⥤ LatticeContext.{u} where
  obj := powerObject
  map R := R.lift
  map_id K := ClassicalBond.lift_id K.incidence
  map_comp R Q := ClassicalBond.lift_comp Q R

noncomputable def classicalPowerFullyFaithful : classicalPower.{u}.FullyFaithful where
  preimage := ClassicalBond.recover
  map_preimage := ClassicalBond.lift_recover
  preimage_map := ClassicalBond.recover_lift

noncomputable instance : classicalPower.{u}.Full := classicalPowerFullyFaithful.full
instance : classicalPower.{u}.Faithful := classicalPowerFullyFaithful.faithful

noncomputable def powerEndofunctor : LatticeContext.{u} ⥤ LatticeContext.{u} where
  obj C := powerObject (underlyingObject C)
  map R := R.rectangle
  map_id C := Bond.rectangle_id C.context
  map_comp R Q := Bond.rectangle_comp Q R

def powerProperty : ObjectProperty LatticeContext.{u} := fun C ↦ ∃ K, C = powerObject K
abbrev PowerContext := powerProperty.FullSubcategory

noncomputable def powerInclusion : PowerContext.{u} ⥤ LatticeContext.{u} := powerProperty.ι

noncomputable def powerFunctor : LatticeContext.{u} ⥤ PowerContext.{u} :=
  powerProperty.lift powerEndofunctor (fun C ↦ ⟨underlyingObject C, rfl⟩)

noncomputable def classicalToPower : ClassicalContext.{u} ⥤ PowerContext.{u} :=
  powerProperty.lift classicalPower (fun K ↦ ⟨K, rfl⟩)

/-- Canonical power comparison and its inverse as a natural isomorphism. -/
noncomputable def powerUnit : 𝟭 LatticeContext.{u} ≅ powerFunctor ⋙ powerInclusion :=
  NatIso.ofComponents (fun C ↦ {
    hom := lambda C.context
    inv := rho C.context
    hom_inv_id := rho_lambda C.context
    inv_hom_id := lambda_rho C.context }) (by
      intro C D R
      exact (Bond.lambda_natural R).symm)

/-- The point-set comparison is also a natural isomorphism. -/
noncomputable def classicalUnit : 𝟭 ClassicalContext.{u} ≅ classicalPower ⋙ underlying :=
  NatIso.ofComponents (fun K ↦ {
    hom := classicalLambda K.incidence
    inv := classicalRho K.incidence
    hom_inv_id := classical_rho_lambda K.incidence
    inv_hom_id := classical_lambda_rho K.incidence }) (by
      intro K L R
      change ClassicalBond.comp (classicalLambda L.incidence) R =
        ClassicalBond.comp (underlyingBond R.lift) (classicalLambda K.incidence)
      have he : underlyingBond R.lift = ClassicalBond.recover R.lift.rectangle := by
        apply ClassicalBond.ext
        intro S T
        exact (R.lift.rectangle_singleton S T).symm
      rw [he]
      exact (classical_lambda_natural R).symm)

end BondChecks.Categorical

namespace BondChecks.Categorical
open CharacterizationsChecks CategoryTheory
open scoped Std.Internal.Order
universe v

/-- The explicit classical unit has exactly the claimed lifted component. -/
theorem classical_lambda_coherence (K : ClassicalContext.{v}) :
    (classicalLambda K.incidence).lift = lambda (power K.incidence) := by
  apply Bond.ext
  intro S B
  rw [lambda_incidence]
  change (∀ a, S a → ∀ T, B T → ∀ t, T t → K.incidence a t) ↔
    ∀ T, B T → ∀ a, S a → ∀ t, T t → K.incidence a t
  exact ⟨fun h T hT a ha t ht ↦ h a ha T hT t ht,
    fun h a ha T hT t ht ↦ h T hT a ha t ht⟩

theorem classical_rho_coherence (K : ClassicalContext.{v}) :
    (classicalRho K.incidence).lift = rho (power K.incidence) := by
  apply Bond.ext
  intro A T
  rw [rho_incidence]
  change (∀ S, A S → ∀ t, T t → ∀ a, S a → K.incidence a t) ↔
    ∀ S, A S → ∀ a, S a → ∀ t, T t → K.incidence a t
  exact ⟨fun h S hS a ha t ht ↦ h S hS t ht a ha,
    fun h S hS t ht a ha ↦ h S hS a ha t ht⟩

theorem underlying_lambda_coherence (C : LatticeContext.{v}) :
    underlyingBond (lambda C.context) = classicalLambda C.context.incidence :=
  ClassicalBond.ext (fun a T ↦ lambda_incidence C.context a T)

theorem underlying_rho_coherence (C : LatticeContext.{v}) :
    underlyingBond (rho C.context) = classicalRho C.context.incidence :=
  ClassicalBond.ext (fun S t ↦ rho_incidence C.context S t)

theorem rectangle_lambda_coherence (C : LatticeContext.{v}) :
    (lambda C.context).rectangle = lambda (power C.context.incidence) := by
  have he : (lambda C.context).rectangle = (underlyingBond (lambda C.context)).lift :=
    Bond.ext (fun _ _ ↦ Iff.rfl)
  rw [he, underlying_lambda_coherence]
  exact classical_lambda_coherence (underlyingObject C)

theorem rectangle_rho_coherence (C : LatticeContext.{v}) :
    (rho C.context).rectangle = rho (power C.context.incidence) := by
  have he : (rho C.context).rectangle = (underlyingBond (rho C.context)).lift :=
    Bond.ext (fun _ _ ↦ Iff.rfl)
  rw [he, underlying_rho_coherence]
  exact classical_rho_coherence (underlyingObject C)

noncomputable def classicalCounit : underlying.{v} ⋙ classicalPower ≅ 𝟭 LatticeContext.{v} :=
  NatIso.ofComponents (fun C ↦ {
    hom := rho C.context
    inv := lambda C.context
    hom_inv_id := lambda_rho C.context
    inv_hom_id := rho_lambda C.context }) (by
      intro C D R
      exact powerUnit.inv.naturality R)

/-- The specified classical/power comparison, including the Mathlib triangle field. -/
noncomputable def classicalEquivalence : ClassicalContext.{v} ≌ LatticeContext.{v} where
  functor := classicalPower
  inverse := underlying
  unitIso := classicalUnit
  counitIso := classicalCounit
  functor_unitIso_comp K := by
    change Bond.comp (rho (power K.incidence)) (classicalLambda K.incidence).lift = Bond.id _
    rw [classical_lambda_coherence]
    exact rho_lambda (power K.incidence)

noncomputable def powerCounit : powerInclusion.{v} ⋙ powerFunctor ≅ 𝟭 PowerContext.{v} :=
  NatIso.ofComponents (fun C ↦ powerProperty.isoMk {
    hom := rho C.obj.context
    inv := lambda C.obj.context
    hom_inv_id := lambda_rho C.obj.context
    inv_hom_id := rho_lambda C.obj.context }) (by
      intro C D R
      apply ObjectProperty.hom_ext
      exact powerUnit.inv.naturality R.hom)

/-- Reflection/coreflection equivalence with the actual full subcategory of power contexts. -/
noncomputable def powerEquivalence : LatticeContext.{v} ≌ PowerContext.{v} where
  functor := powerFunctor
  inverse := powerInclusion
  unitIso := powerUnit
  counitIso := powerCounit
  functor_unitIso_comp C := by
    apply ObjectProperty.hom_ext
    change Bond.comp (rho (power C.context.incidence)) (lambda C.context).rectangle = Bond.id _
    rw [rectangle_lambda_coherence]
    exact rho_lambda (power C.context.incidence)

noncomputable def powerReflection :
    powerFunctor.{v} ⊣ powerInclusion := powerEquivalence.toAdjunction
noncomputable def powerCoreflection : powerInclusion.{v} ⊣ powerFunctor :=
  powerEquivalence.symm.toAdjunction
noncomputable def classicalLeftAdjunction : classicalPower.{v} ⊣ underlying :=
  classicalEquivalence.toAdjunction
noncomputable def classicalRightAdjunction : underlying.{v} ⊣ classicalPower :=
  classicalEquivalence.symm.toAdjunction

/-- The reflection units are epimorphisms because the displayed units are isomorphisms. -/
theorem power_unit_epi (C : LatticeContext.{v}) : Epi (powerUnit.hom.app C) := inferInstance

end BondChecks.Categorical

namespace BondChecks.Categorical
open CharacterizationsChecks CategoryTheory
open scoped Std.Internal.Order
universe v

/-- Functional and bond categories have the same objects but different arrows. -/
structure FunctionalContext where
  original : LatticeContext.{v}

instance : Category FunctionalContext.{v} where
  Hom C D := Info C.original.context D.original.context
  id C := Info.id C.original.context
  comp a b := Info.comp b a
  id_comp _ := Info.ext rfl rfl
  comp_id _ := Info.ext rfl rfl
  assoc _ _ _ := Info.ext rfl rfl

structure ClassicalInfoContext where
  original : ClassicalContext.{v}

instance : Category ClassicalInfoContext.{v} where
  Hom C D := PointInfo C.original.incidence D.original.incidence
  id C := PointInfo.id C.original.incidence
  comp a b := PointInfo.comp b a
  id_comp _ := PointInfo.ext rfl rfl
  comp_id _ := PointInfo.ext rfl rfl
  assoc _ _ _ := PointInfo.ext rfl rfl

/-- Forgetting lattice operations is bijective on functional hom-sets. -/
def underlyingInfo : FunctionalContext.{v} ⥤ ClassicalInfoContext.{v} where
  obj C := ⟨underlyingObject C.original⟩
  map a := ⟨a.obj, a.attr, a.law⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def underlyingInfoFullyFaithful : underlyingInfo.{v}.FullyFaithful where
  preimage a := ⟨a.obj, a.attr, a.law⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

instance : underlyingInfo.{v}.Full := underlyingInfoFullyFaithful.full
instance : underlyingInfo.{v}.Faithful := underlyingInfoFullyFaithful.faithful

def classicalInfoPower : ClassicalInfoContext.{v} ⥤ FunctionalContext.{v} where
  obj C := ⟨powerObject C.original⟩
  map a := a.lift
  map_id C := PointInfo.lift_id C.original.incidence
  map_comp a b := PointInfo.lift_comp b a

instance : classicalInfoPower.{v}.Faithful where
  map_injective h := PointInfo.lift_faithful h

def powerInfoEndofunctor : FunctionalContext.{v} ⥤ FunctionalContext.{v} :=
  underlyingInfo ⋙ classicalInfoPower

def powerInfoProperty : ObjectProperty FunctionalContext.{v} :=
  fun C ↦ powerProperty C.original
abbrev PowerInfoContext := powerInfoProperty.FullSubcategory

def powerInfo : FunctionalContext.{v} ⥤ PowerInfoContext.{v} :=
  powerInfoProperty.lift powerInfoEndofunctor
    (fun C ↦ ⟨underlyingObject C.original, rfl⟩)

instance : powerInfo.{v}.Faithful where
  map_injective {C D} {a b} h := by
    have he := congrArg (fun m ↦ m.hom) h
    exact Info.ext (PointInfo.image_faithful (congrArg Info.obj he))
      (PointInfo.image_faithful (congrArg Info.attr he))

/-- Bijections and the incidence law automatically give the reverse incidence law. -/
noncomputable def infoIso {C D : FunctionalContext.{v}} (a : C ⟶ D)
    (hf : Function.Bijective a.obj) (hg : Function.Bijective a.attr) : C ≅ D := by
  let f := Equiv.ofBijective a.obj hf
  let g := Equiv.ofBijective a.attr hg
  refine { hom := a, inv := ⟨f.symm, g.symm, ?_⟩, hom_inv_id := ?_, inv_hom_id := ?_ }
  · intro b u
    have he := a.law (f.symm b) (g.symm u)
    change C.original.context.incidence (f.symm b) (g (g.symm u)) ↔
      D.original.context.incidence (f (f.symm b)) (g.symm u) at he
    rw [g.apply_symm_apply, f.apply_symm_apply] at he
    exact he.symm
  · exact Info.ext (funext f.symm_apply_apply) (funext g.apply_symm_apply)
  · exact Info.ext (funext f.apply_symm_apply) (funext g.symm_apply_apply)

theorem bijective_from_inverse {A B : Type v} (f : A → B) (g : B → A)
    (hgf : ∀ a, g (f a) = a) (hfg : ∀ b, f (g b) = b) : Function.Bijective f :=
  ⟨fun _ _ h ↦ (hgf _).symm.trans ((congrArg g h).trans (hgf _)),
    fun b ↦ ⟨g b, hfg b⟩⟩

/-- Exact component criterion for isomorphisms, including the converse incidence law above. -/
theorem info_isIso_iff {C D : FunctionalContext.{v}} (a : C ⟶ D) :
    IsIso a ↔ Function.Bijective a.obj ∧ Function.Bijective a.attr := by
  constructor
  · intro h
    let _ : IsIso a := h
    have h1 := congrArg Info.obj (IsIso.hom_inv_id a)
    have h2 := congrArg Info.obj (IsIso.inv_hom_id a)
    have h3 := congrArg Info.attr (IsIso.hom_inv_id a)
    have h4 := congrArg Info.attr (IsIso.inv_hom_id a)
    exact ⟨bijective_from_inverse a.obj (inv a).obj
        (fun x ↦ congrFun h1 x) (fun y ↦ congrFun h2 y),
      bijective_from_inverse a.attr (inv a).attr
        (fun t ↦ congrFun h4 t) (fun u ↦ congrFun h3 u)⟩
  · intro ⟨hf, hg⟩
    exact (infoIso a hf hg).isIso_hom

/-- Full faithfulness preserves and reflects invertibility. -/
theorem underlyingInfo_isIso_iff {C D : FunctionalContext.{v}} (a : C ⟶ D) :
    IsIso (underlyingInfo.map a) ↔ IsIso a := by
  constructor
  · intro h
    let _ : IsIso (underlyingInfo.map a) := h
    exact underlyingInfoFullyFaithful.isIso_of_isIso_map a
  · intro h
    let _ : IsIso a := h
    infer_instance

/-- The induced-bond operation is a genuine functor on the same objects. -/
noncomputable def inducedBond : FunctionalContext.{v} ⥤ LatticeContext.{v} where
  obj C := C.original
  map a := a.induced
  map_id C := Info.induced_id C.original.context
  map_comp a b := Info.induced_comp b a

/-- A quotient object retains exactly its original context. -/
structure QuotientContext where
  original : LatticeContext.{v}

theorem quotientToBond_injective {X U Y V : Type v}
    [Lean.Order.CompleteLattice X] [Lean.Order.CompleteLattice U]
    [Lean.Order.CompleteLattice Y] [Lean.Order.CompleteLattice V]
    {I : Context X U} {J : Context Y V} {a b : Info.QHom I J}
    (h : Info.quotientToBond a = Info.quotientToBond b) : a = b :=
  (Info.bond_quotient_roundtrip a).symm.trans
    ((congrArg Info.bondToQuotient h).trans (Info.bond_quotient_roundtrip b))

noncomputable instance : Category QuotientContext.{v} where
  Hom C D := Info.QHom C.original.context D.original.context
  id C := Quotient.mk _ (Info.id C.original.context)
  comp a b := Info.quotientComp b a
  id_comp a := by
    apply quotientToBond_injective
    rw [Info.quotientToBond_comp]
    exact (congrArg (fun R ↦ Bond.comp (Info.quotientToBond a) R)
      (Info.induced_id _)).trans (Bond.comp_id _)
  comp_id a := by
    apply quotientToBond_injective
    rw [Info.quotientToBond_comp]
    exact (congrArg (fun R ↦ Bond.comp R (Info.quotientToBond a))
      (Info.induced_id _)).trans (Bond.id_comp _)
  assoc a b c := by
    apply quotientToBond_injective
    simp only [Info.quotientToBond_comp]
    exact Bond.assoc _ _ _

noncomputable def quotientFunctor : FunctionalContext.{v} ⥤ QuotientContext.{v} where
  obj C := ⟨C.original⟩
  map a := Quotient.mk _ a

noncomputable def quotientBonds : QuotientContext.{v} ⥤ LatticeContext.{v} where
  obj C := C.original
  map := Info.quotientToBond
  map_id C := Info.induced_id C.original.context
  map_comp a b := Info.quotientToBond_comp b a

noncomputable def bondQuotient : LatticeContext.{v} ⥤ QuotientContext.{v} where
  obj C := ⟨C⟩
  map := Info.bondToQuotient
  map_id C := by
    apply quotientToBond_injective
    exact (Info.quotient_bond_roundtrip (Bond.id C.context)).trans (Info.induced_id _).symm
  map_comp a b := by
    apply quotientToBond_injective
    change Info.quotientToBond (Info.bondToQuotient (Bond.comp b a)) =
      Info.quotientToBond (Info.quotientComp (Info.bondToQuotient b) (Info.bondToQuotient a))
    rw [Info.quotient_bond_roundtrip, Info.quotientToBond_comp,
      Info.quotient_bond_roundtrip, Info.quotient_bond_roundtrip]

/-- Both inverse functors retain objects, and inverse laws hold strictly. -/
theorem quotient_bond_functor_inverse : quotientBonds.{v} ⋙ bondQuotient = 𝟭 QuotientContext := by
  refine CategoryTheory.Functor.hext (F := quotientBonds ⋙ bondQuotient)
    (G := 𝟭 QuotientContext) (fun C ↦ by cases C; rfl) ?_
  intro C D a
  exact heq_of_eq (Info.bond_quotient_roundtrip a)

theorem bond_quotient_functor_inverse : bondQuotient.{v} ⋙ quotientBonds = 𝟭 LatticeContext := by
  refine CategoryTheory.Functor.hext (F := bondQuotient ⋙ quotientBonds)
    (G := 𝟭 LatticeContext) (fun _ ↦ rfl) ?_
  intro C D a
  exact heq_of_eq (Info.quotient_bond_roundtrip a)

end BondChecks.Categorical

namespace BondChecks.Categorical
open CharacterizationsChecks CategoryTheory
universe v

noncomputable def quotientBondUnit : 𝟭 QuotientContext.{v} ≅ quotientBonds ⋙ bondQuotient :=
  NatIso.ofComponents (fun C ↦ Iso.refl C) (by
    intro C D a
    change a ≫ (𝟙 D) = (𝟙 C) ≫ Info.bondToQuotient (Info.quotientToBond a)
    rw [Category.comp_id, Category.id_comp, Info.bond_quotient_roundtrip])

noncomputable def quotientBondCounit : bondQuotient.{v} ⋙ quotientBonds ≅ 𝟭 LatticeContext :=
  NatIso.ofComponents (fun C ↦ Iso.refl C) (by
    intro C D a
    change Info.quotientToBond (Info.bondToQuotient a) ≫ (𝟙 D) = (𝟙 C) ≫ a
    rw [Category.comp_id, Category.id_comp, Info.quotient_bond_roundtrip])

/--
The bond quotient is an equivalence with strict inverse functors, not merely a correspondence.
-/
noncomputable def quotientBondEquivalence : QuotientContext.{v} ≌ LatticeContext.{v} where
  functor := quotientBonds
  inverse := bondQuotient
  unitIso := quotientBondUnit
  counitIso := quotientBondCounit
  functor_unitIso_comp C := by
    change Bond.comp (Bond.id C.original.context)
      (Info.id C.original.context).induced = Bond.id _
    rw [Info.induced_id, Bond.id_comp]

end BondChecks.Categorical

namespace BondChecks.Categorical
open CharacterizationsChecks CategoryTheory
universe z
open scoped Std.Internal.Order

noncomputable def powerFullyFaithful : powerFunctor.{z}.FullyFaithful where
  preimage {C D} R := Bond.comp (rho D.context) (Bond.comp R.hom (lambda C.context))
  map_preimage {C D} R := powerProperty.hom_ext
    (Bond.rectangle_full (I := C.context) (J := D.context) R.hom)
  preimage_map {C D} R := Bond.rectangle_faithful _ _
    (Bond.rectangle_full (I := C.context) (J := D.context) R.rectangle)

noncomputable instance : powerFunctor.{z}.Full := powerFullyFaithful.full
instance : powerFunctor.{z}.Faithful := powerFullyFaithful.faithful

noncomputable def classicalToPowerFullyFaithful : classicalToPower.{z}.FullyFaithful where
  preimage R := ClassicalBond.recover R.hom
  map_preimage R := powerProperty.hom_ext (ClassicalBond.lift_recover R.hom)
  preimage_map := ClassicalBond.recover_lift

noncomputable instance : classicalToPower.{z}.Full := classicalToPowerFullyFaithful.full
instance : classicalToPower.{z}.Faithful := classicalToPowerFullyFaithful.faithful

end BondChecks.Categorical
