module

public import CharacterizationsChecks.Examples
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Bundled categories, functors and the quotient adjoint equivalence

This module packages the already checked component laws in Mathlib's `Category`, `Functor`,
`NatIso`, `Equivalence` and `Adjunction` structures. No replacement categorical axioms are used.
-/

@[expose] public section

universe u

namespace CharacterizationsChecks.MathlibCategory

open CategoryTheory

/-- A bundled lattice-theoretic context, with both complete-lattice structures retained. -/
structure LTContext where
  objects : Type u
  attributes : Type u
  objectLattice : Lean.Order.CompleteLattice objects
  attributeLattice : Lean.Order.CompleteLattice attributes
  context : @Context objects attributes objectLattice attributeLattice

attribute [instance] LTContext.objectLattice LTContext.attributeLattice

instance : Category LTContext.{u} where
  Hom C D := Hom C.context D.context
  id C := Hom.id C.context
  comp a b := Hom.comp b a
  id_comp := Hom.comp_id
  comp_id := Hom.id_comp
  assoc a b c := Hom.assoc a b c

def ofContext {X : Type u} {U : Type u} [Lean.Order.CompleteLattice X]
    [Lean.Order.CompleteLattice U] (I : Context X U) : LTContext.{u} :=
  ⟨X, U, inferInstance, inferInstance, I⟩

noncomputable def conceptObject (C : LTContext.{u}) : LTContext.{u} :=
  ofContext C.context.concept

noncomputable def conceptFunctor : LTContext.{u} ⥤ LTContext.{u} where
  obj := conceptObject
  map a := Hom.map a
  map_id C := Hom.map_id C.context
  map_comp a b := Hom.map_comp a b

def conceptClosed : ObjectProperty LTContext.{u} :=
  fun C ↦ (∀ a, C.context.c a = a) ∧ ∀ t, C.context.d t = t

abbrev ConceptContext := conceptClosed.FullSubcategory

noncomputable def P : LTContext.{u} ⥤ ConceptContext.{u} :=
  conceptClosed.lift conceptFunctor (fun C ↦ ⟨C.context.concept_c, C.context.concept_d⟩)

def inclusion : ConceptContext.{u} ⥤ LTContext.{u} := conceptClosed.ι

/-- Objects of the quotient retain the entire original context. -/
structure QuotientContext where
  original : LTContext.{u}

instance : Category QuotientContext.{u} where
  Hom C D := Hom.QHom C.original.context D.original.context
  id C := Hom.quotient (Hom.id C.original.context)
  comp a b := Hom.quotientComp b a
  id_comp := Hom.quotient_comp_id
  comp_id := Hom.quotient_id_comp
  assoc a b c := Hom.quotient_assoc a b c

def quotientFunctor : LTContext.{u} ⥤ QuotientContext.{u} where
  obj C := ⟨C⟩
  map a := Hom.quotient a

noncomputable def quotientConceptFunctor : QuotientContext.{u} ⥤ LTContext.{u} where
  obj C := conceptObject C.original
  map a := Hom.quotientMap a
  map_id C := Hom.map_id C.original.context
  map_comp a b := Hom.quotientMap_comp a b

noncomputable def quotientP : QuotientContext.{u} ⥤ ConceptContext.{u} :=
  conceptClosed.lift quotientConceptFunctor
    (fun C ↦ ⟨C.original.context.concept_c, C.original.context.concept_d⟩)

def quotientInclusion : ConceptContext.{u} ⥤ QuotientContext.{u} :=
  inclusion ⋙ quotientFunctor

noncomputable def quotientUnit :
    𝟭 QuotientContext.{u} ≅ quotientP ⋙ quotientInclusion :=
  NatIso.ofComponents (fun C ↦ {
    hom := Hom.quotient (Hom.retract C.original.context)
    inv := Hom.quotient (Hom.sectionMap C.original.context)
    hom_inv_id := (Hom.quotient_retraction_inverse C.original.context).2
    inv_hom_id := (Hom.quotient_retraction_inverse C.original.context).1 }) (by
      intro C D a
      refine Quotient.inductionOn a ?_
      intro a
      exact Hom.quotient_unit_natural a)

noncomputable def quotientCounit :
    quotientInclusion ⋙ quotientP ≅ 𝟭 ConceptContext.{u} :=
  NatIso.ofComponents (fun C ↦ conceptClosed.isoMk {
    hom := Hom.sectionMap C.obj.context
    inv := Hom.retract C.obj.context
    hom_inv_id := Hom.retract_section C.obj.context
    inv_hom_id := Hom.section_retract_eq_of_closed C.obj.context C.property.1 C.property.2 }) (by
      intro C D a
      apply ObjectProperty.hom_ext
      exact Hom.counit_natural D.property.1 a.hom)

/-- Theorem 4.7 as an actual Mathlib equivalence, including the adjunction triangle field. -/
noncomputable def quotientEquivalence : QuotientContext.{u} ≌ ConceptContext.{u} where
  functor := quotientP
  inverse := quotientInclusion
  unitIso := quotientUnit
  counitIso := quotientCounit
  functor_unitIso_comp C := by
    apply ObjectProperty.hom_ext
    exact Hom.quotient_first_triangle C.original.context

/-- The associated Mathlib adjunction uses the same specified functors. -/
noncomputable def quotientAdjunction : quotientP.{u} ⊣ quotientInclusion :=
  quotientEquivalence.toAdjunction

def rightClosed : ObjectProperty LTContext.{u} := fun C ↦ ∀ t, C.context.d t = t
def leftClosed : ObjectProperty LTContext.{u} := fun C ↦ ∀ a, C.context.c a = a

abbrev RightContext := rightClosed.FullSubcategory
abbrev LeftContext := leftClosed.FullSubcategory

noncomputable def rightP : RightContext.{u} ⥤ ConceptContext.{u} := rightClosed.ι ⋙ P
noncomputable def leftP : LeftContext.{u} ⥤ ConceptContext.{u} := leftClosed.ι ⋙ P

def rightInclusion : ConceptContext.{u} ⥤ RightContext.{u} :=
  conceptClosed.ιOfLE (fun _ h ↦ h.2)

def leftInclusion : ConceptContext.{u} ⥤ LeftContext.{u} :=
  conceptClosed.ιOfLE (fun _ h ↦ h.1)

theorem retract_natural (C D : LTContext.{u}) (hc : rightClosed C) (a : C ⟶ D) :
    Hom.comp (Hom.retract D.context) a = Hom.comp (Hom.map a) (Hom.retract C.context) := by
  apply Hom.ext
  · exact funext (fun x ↦ Subtype.ext (normalized_invariant a.law x).symm)
  · exact funext (fun t ↦ (hc (a.attr t.val)).symm)

theorem map_section (C : LTContext.{u}) :
    Hom.map (Hom.sectionMap C.context) = Hom.sectionMap C.context.concept := by
  apply Hom.ext
  · exact funext (fun a ↦ C.context.closeExtent_closed a.val)
  · exact funext (fun t ↦ congrArg C.context.concept.closeIntent
      (C.context.closeIntent_closed t))

noncomputable def rightUnit : 𝟭 RightContext.{u} ⟶ rightP ⋙ rightInclusion where
  app C := ObjectProperty.homMk (Hom.retract C.obj.context)
  naturality C D a := rightClosed.hom_ext (retract_natural C.obj D.obj C.property a.hom)

noncomputable def rightCounit : rightInclusion ⋙ rightP ⟶ 𝟭 ConceptContext.{u} where
  app C := ObjectProperty.homMk (Hom.sectionMap C.obj.context)
  naturality _ D a := conceptClosed.hom_ext (Hom.counit_natural D.property.1 a.hom)

/-- Proposition 4.5, reflection as an actual Mathlib adjunction. -/
noncomputable def rightAdjunction : rightP.{u} ⊣ rightInclusion where
  unit := rightUnit
  counit := rightCounit
  left_triangle_components C := by
    apply ObjectProperty.hom_ext
    change Hom.comp (Hom.sectionMap C.obj.context.concept)
      (Hom.map (Hom.retract C.obj.context)) = Hom.id _
    rw [Hom.map_retract]
    exact Hom.section_retract_eq_of_closed _ C.obj.context.concept_c C.obj.context.concept_d
  right_triangle_components C := by
    apply ObjectProperty.hom_ext
    exact Hom.section_retract_eq_of_closed C.obj.context C.property.1 C.property.2

noncomputable def leftUnit : 𝟭 ConceptContext.{u} ⟶ leftInclusion ⋙ leftP where
  app C := ObjectProperty.homMk (Hom.retract C.obj.context)
  naturality C D a := conceptClosed.hom_ext (retract_natural C.obj D.obj C.property.2 a.hom)

noncomputable def leftCounit : leftP ⋙ leftInclusion ⟶ 𝟭 LeftContext.{u} where
  app C := ObjectProperty.homMk (Hom.sectionMap C.obj.context)
  naturality _ D a := leftClosed.hom_ext (Hom.counit_natural D.property a.hom)

/-- Proposition 4.5, coreflection with the dual variance and both triangle fields checked. -/
noncomputable def leftAdjunction : leftInclusion.{u} ⊣ leftP where
  unit := leftUnit
  counit := leftCounit
  left_triangle_components C := by
    apply ObjectProperty.hom_ext
    exact Hom.section_retract_eq_of_closed C.obj.context C.property.1 C.property.2
  right_triangle_components C := by
    apply ObjectProperty.hom_ext
    change Hom.comp (Hom.map (Hom.sectionMap C.obj.context))
      (Hom.retract C.obj.context.concept) = Hom.id _
    rw [map_section]
    exact Hom.section_retract_eq_of_closed _ C.obj.context.concept_c C.obj.context.concept_d

instance : conceptFunctor.{u}.Full where
  map_surjective a := ⟨Hom.lift a, Hom.map_lift a⟩

/-- Ordinary classifications, equivalently binary Chu incidences in relational form. -/
structure Classification where
  objects : Type u
  attributes : Type u
  incidence : objects → attributes → Prop

theorem relation_ext {C D : Classification.{u}} {a b : RelationHom C.incidence D.incidence}
    (hf : a.obj = b.obj) (hg : a.attr = b.attr) : a = b := by
  cases a
  cases b
  cases hf
  cases hg
  rfl

instance : Category Classification.{u} where
  Hom C D := RelationHom C.incidence D.incidence
  id C := RelationHom.id C.incidence
  comp a b := RelationHom.comp b a
  id_comp _ := relation_ext rfl rfl
  comp_id _ := relation_ext rfl rfl
  assoc _ _ _ := relation_ext rfl rfl

def chuFunctor : LTContext.{u} ⥤ Classification.{u} where
  obj C := ⟨C.objects, C.attributes, C.context.incidence⟩
  map a := forgetHom a
  map_id C := forget_id C.context
  map_comp a b := forget_comp a b

def chuFullyFaithful : chuFunctor.{u}.FullyFaithful where
  preimage {C D} a := restoreHom (I := C.context) (J := D.context) a
  map_preimage {C D} a := forget_restore (I := C.context) (J := D.context) a
  preimage_map a := restore_forget a

instance : chuFunctor.{u}.Full := chuFullyFaithful.full
instance : chuFunctor.{u}.Faithful := chuFullyFaithful.faithful

open scoped Std.Internal.Order

noncomputable def powersetFunctor : Classification.{u} ⥤ LTContext.{u} where
  obj C := ofContext (powersetContext C.incidence)
  map a := ⟨image a.obj, image a.attr, powerset_lift_law a.law⟩
  map_id _ := Hom.ext image_id image_id
  map_comp a b := Hom.ext (image_comp a.obj b.obj) (image_comp b.attr a.attr)

instance : powersetFunctor.{u}.Faithful where
  map_injective := by
    intro C D a b h
    exact relation_ext (image_faithful (congrArg Hom.obj h))
      (image_faithful (congrArg Hom.attr h))

theorem powersetFunctor_not_full : ¬ powersetFunctor.{0}.Full := by
  intro h
  let C : Classification := ⟨Unit, Unit, fun _ _ ↦ True⟩
  let D : Classification := ⟨Bool, Unit, fun _ _ ↦ True⟩
  let a : powersetFunctor.obj C ⟶ powersetFunctor.obj D := nonPointPowersetHom
  obtain ⟨b, hb⟩ := h.map_surjective a
  exact discrete_not_from_point_map ⟨b.obj, congrArg Hom.obj hb⟩

theorem conceptFunctor_not_faithful : ¬ conceptFunctor.{0}.Faithful := by
  intro h
  obtain ⟨a, b, hab, he⟩ := concept_functor_not_faithful
  exact hab (h.map_injective (X := ofContext Five.space.theta)
    (Y := ofContext Five.space.theta) he)

noncomputable def characteristic (p : Prop) : Bool := @decide p (Classical.propDecidable p)

theorem characteristic_eq_iff (p q : Prop) : characteristic p = characteristic q ↔ (p ↔ q) := by
  classical
  by_cases hp : p <;> by_cases hq : q <;> simp [characteristic, hp, hq]

/-- Literal binary Chu spaces; the incidence values have type `Bool`. -/
structure BinaryChu where
  objects : Type u
  attributes : Type u
  incidence : objects → attributes → Bool

structure BinaryChuHom (C D : BinaryChu.{u}) where
  obj : C.objects → D.objects
  attr : D.attributes → C.attributes
  law : ∀ a t, C.incidence a (attr t) = D.incidence (obj a) t

theorem binaryChu_ext {C D : BinaryChu.{u}} {a b : BinaryChuHom C D}
    (hf : a.obj = b.obj) (hg : a.attr = b.attr) : a = b := by
  cases a
  cases b
  cases hf
  cases hg
  rfl

instance : Category BinaryChu.{u} where
  Hom := BinaryChuHom
  id _ := ⟨fun a ↦ a, fun t ↦ t, fun _ _ ↦ rfl⟩
  comp a b := ⟨fun x ↦ b.obj (a.obj x), fun t ↦ a.attr (b.attr t),
    fun x t ↦ (a.law x (b.attr t)).trans (b.law (a.obj x) t)⟩
  id_comp _ := binaryChu_ext rfl rfl
  comp_id _ := binaryChu_ext rfl rfl
  assoc _ _ _ := binaryChu_ext rfl rfl

noncomputable def binaryChuFunctor : LTContext.{u} ⥤ BinaryChu.{u} where
  obj C := ⟨C.objects, C.attributes, fun a t ↦ characteristic (C.context.incidence a t)⟩
  map a := ⟨a.obj, a.attr, fun x t ↦ (characteristic_eq_iff _ _).mpr (a.law x t)⟩
  map_id _ := binaryChu_ext rfl rfl
  map_comp _ _ := binaryChu_ext rfl rfl

noncomputable def binaryChuFullyFaithful : binaryChuFunctor.{u}.FullyFaithful where
  preimage a := ⟨a.obj, a.attr, fun x t ↦ (characteristic_eq_iff _ _).mp (a.law x t)⟩
  map_preimage _ := binaryChu_ext rfl rfl
  preimage_map _ := Hom.ext rfl rfl

instance : binaryChuFunctor.{u}.Full := binaryChuFullyFaithful.full
instance : binaryChuFunctor.{u}.Faithful := binaryChuFullyFaithful.faithful

/-- The unrestricted inclusion has no left adjoint, in the bundled categories themselves. -/
theorem inclusion_no_left_adjoint :
    ¬ ∃ L : LTContext.{0} ⥤ ConceptContext.{0}, Nonempty (L ⊣ inclusion) := by
  intro ⟨L, ⟨adj⟩⟩
  let T := ofContext TotalObstruction.T
  let S : ConceptContext := ⟨ofContext TotalObstruction.S, TotalObstruction.S_closed⟩
  let I := (L.obj T).obj.context
  apply TotalObstruction.no_left_adjoint_hom_bijection I (L.obj T).property.2
  refine ⟨fun a ↦ (adj.homEquiv T S) (ObjectProperty.homMk a), ?_⟩
  intro b
  refine ⟨((adj.homEquiv T S).symm b).hom, ?_⟩
  exact (adj.homEquiv T S).apply_symm_apply b

/-- The dual obstruction excludes every right adjoint to the same inclusion. -/
theorem inclusion_no_right_adjoint :
    ¬ ∃ R : LTContext.{0} ⥤ ConceptContext.{0}, Nonempty (inclusion ⊣ R) := by
  intro ⟨R, ⟨adj⟩⟩
  let T := ofContext TotalObstruction.T
  let S : ConceptContext := ⟨ofContext TotalObstruction.S, TotalObstruction.S_closed⟩
  let I := (R.obj T).obj.context
  apply TotalObstruction.no_right_adjoint_hom_bijection I (R.obj T).property.1
  refine ⟨fun a ↦ (adj.homEquiv S T).symm (ObjectProperty.homMk a), ?_⟩
  intro b
  refine ⟨((adj.homEquiv S T) b).hom, ?_⟩
  exact (adj.homEquiv S T).symm_apply_apply b

end CharacterizationsChecks.MathlibCategory
