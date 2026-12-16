module

public import BondChecksComplete

/-!
# Supplementary comparisons from the manuscript revision

Normalized component tests, the classical power square, Sup equivalences, and
terminality under classical, monotone, and join-preserving morphism conventions.
-/

@[expose] public section
open CharacterizationsChecks BondChecks Lean.Order
open scoped Std.Internal.Order
universe u v w x
namespace BondChecks.Revision
variable {X : Type u} {U : Type v} {Y : Type w} {V : Type x}
variable [Lean.Order.CompleteLattice X] [Lean.Order.CompleteLattice U]
variable [Lean.Order.CompleteLattice Y] [Lean.Order.CompleteLattice V]
variable {I : Context X U} {J : Context Y V}
theorem induced_iff_closed_object (a b : Info I J) :
    a.induced = b.induced ↔ (fun x ↦ J.c (a.obj x)) = (fun x ↦ J.c (b.obj x)) := by
  constructor
  · intro h
    exact congrArg Info.obj ((Info.induced_eq_iff_normalize_eq a b).mp h)
  · intro h
    apply Bond.ext
    intro z t
    exact (Info.induced_incidence a z t).trans
      (((row_profile_iff J (a.obj z) (b.obj z)).mpr (congrFun h z) t).trans
        (Info.induced_incidence b z t).symm)
theorem induced_iff_closed_attribute (a b : Info I J) :
    a.induced = b.induced ↔ (fun t ↦ I.d (a.attr t)) = (fun t ↦ I.d (b.attr t)) := by
  constructor
  · intro h
    exact congrArg Info.attr ((Info.induced_eq_iff_normalize_eq a b).mp h)
  · intro h
    apply Bond.ext
    intro z t
    exact (Info.induced_incidence a z t).trans ((a.law z t).symm.trans
      (((column_profile_iff I (a.attr t) (b.attr t)).mpr (congrFun h t) z).trans
        ((b.law z t).trans (Info.induced_incidence b z t).symm)))
theorem object_determines_closed_attribute (a b : Info I J) (h : a.obj = b.obj) :
    (fun t ↦ I.d (a.attr t)) = (fun t ↦ I.d (b.attr t)) := by
  apply (induced_iff_closed_attribute a b).mp
  apply (induced_iff_closed_object a b).mpr
  exact congrArg (fun f ↦ fun z ↦ J.c (f z)) h
theorem concept_target_adjunction (a : Info I J) (hJ : ∀ y, J.c y = y) :
    CharacterizationsChecks.Adjunction a.obj (fun y ↦ I.G (a.attr (J.F y))) := by
  intro z y
  calc a.obj z ⊑ y ↔ J.incidence (a.obj z) (J.F y) := by
         rw [J.incidence_iff_le_G]
         change a.obj z ⊑ y ↔ a.obj z ⊑ J.c y
         rw [hJ]
       _ ↔ I.incidence z (a.attr (J.F y)) := (a.law z (J.F y)).symm
       _ ↔ z ⊑ I.G (a.attr (J.F y)) := I.incidence_iff_le_G _ _
end BondChecks.Revision

namespace BondChecks.Categorical
open CharacterizationsChecks CategoryTheory Lean.Order Lean.Order.PartialOrder
open scoped Std.Internal.Order

/-- The classical induced-bond functor, with no separation assumption. -/
noncomputable def classicalInduced : ClassicalInfoContext.{u} ⥤ ClassicalContext.{u} where
  obj C := C.original
  map a := ClassicalBond.recover a.lift.induced
  map_id C := by
    apply ClassicalBond.lift_injective
    rw [ClassicalBond.lift_recover]
    change (PointInfo.id C.original.incidence).lift.induced =
      (ClassicalBond.id C.original.incidence).lift
    rw [PointInfo.lift_id, Info.induced_id, ClassicalBond.lift_id]
  map_comp a b := by
    apply ClassicalBond.lift_injective
    rw [ClassicalBond.lift_recover]
    change (PointInfo.comp b a).lift.induced =
      (ClassicalBond.comp (ClassicalBond.recover b.lift.induced)
        (ClassicalBond.recover a.lift.induced)).lift
    rw [PointInfo.lift_comp, Info.induced_comp, ClassicalBond.lift_comp,
      ClassicalBond.lift_recover, ClassicalBond.lift_recover]

theorem classical_induced_incidence {C D : ClassicalInfoContext.{u}} (a : C ⟶ D)
    (x : C.original.objects) (t : D.original.attributes) :
    (classicalInduced.map a).rel x t ↔ D.original.incidence (a.obj x) t := by
  change a.lift.induced.rel.incidence (fun z ↦ z = x) (fun v ↦ v = t) ↔ _
  rw [Info.induced_incidence]
  constructor
  · intro h
    exact h (a.obj x) ⟨x, rfl, rfl⟩ t rfl
  · intro h y ⟨z, hz, he⟩ v hv
    subst z; subst y; subst v
    exact h

theorem classical_power_square : classicalInfoPower.{u} ⋙ inducedBond =
    classicalInduced ⋙ classicalPower := by
  refine Functor.hext (fun _ ↦ rfl) ?_
  intro C D a
  exact heq_of_eq (ClassicalBond.lift_recover a.lift.induced).symm

/-- Classical Info has the terminal context with one object and no attributes. -/
def classicalTerminal : ClassicalInfoContext.{u} :=
  ⟨⟨PUnit, PEmpty, fun _ _ ↦ False⟩⟩

def classicalTerminalArrow (C : ClassicalInfoContext.{u}) : C ⟶ classicalTerminal where
  obj _ := PUnit.unit
  attr t := PEmpty.elim t
  law _ t := PEmpty.elim t

theorem classicalTerminal_unique (C : ClassicalInfoContext.{u}) :
    ∃! (_ : C ⟶ classicalTerminal), True := by
  refine ⟨classicalTerminalArrow C, True.intro, fun a _ ↦ ?_⟩
  apply PointInfo.ext
  · apply funext
    intro x
    exact PUnit.ext _ _
  · exact funext (fun t ↦ PEmpty.elim t)

theorem monotone_terminal_obstruction (T : FunctionalContext.{u}) :
    ∃ a b : Info universalSource T.original.context,
      a ≠ b ∧ monotone a.obj ∧ monotone a.attr ∧ monotone b.obj ∧ monotone b.attr := by
  refine ⟨constantInfo T.original.context (fun _ ↦ False),
    constantInfo T.original.context (fun _ ↦ True), ?_,
    fun _ _ _ ↦ rel_refl, fun _ _ _ ↦ rel_refl,
    fun _ _ _ ↦ rel_refl, fun _ _ _ ↦ rel_refl⟩
  intro he
  have h := congrArg (fun a : Info universalSource T.original.context ↦
    a.attr (Sup (fun _ ↦ False)) ()) he
  change False = True at h
  exact Eq.mpr h True.intro

end BondChecks.Categorical

namespace BondChecks.Revision
open CharacterizationsChecks CategoryTheory Lean.Order Lean.Order.PartialOrder
open scoped Std.Internal.Order

theorem preservesJoins_id {X : Type u} [Lean.Order.CompleteLattice X] :
    PreservesJoins (fun x : X ↦ x) := by
  intro S
  exact sup_congr (fun x ↦ ⟨fun h ↦ ⟨x, h, rfl⟩, fun ⟨_, h, he⟩ ↦ he ▸ h⟩)

theorem preservesJoins_comp {X : Type u} {Y : Type v} {Z : Type w}
    [Lean.Order.CompleteLattice X] [Lean.Order.CompleteLattice Y]
    [Lean.Order.CompleteLattice Z] {f : X → Y} {g : Y → Z}
    (hf : PreservesJoins f) (hg : PreservesJoins g) :
    PreservesJoins (fun x ↦ g (f x)) := by
  intro S
  change g (f (Sup S)) = _
  rw [hf S, hg (image f S)]
  apply sup_congr
  intro z
  constructor
  · rintro ⟨y, ⟨x, hx, hxy⟩, hyz⟩
    exact ⟨x, hx, (congrArg g hxy).trans hyz⟩
  · rintro ⟨x, hx, he⟩
    exact ⟨f x, ⟨x, hx, rfl⟩, he⟩

/-- The complete-lattice category Sup, on the project's pinned order foundations. -/
structure SupObject where
  carrier : Type u
  lattice : Lean.Order.CompleteLattice carrier

attribute [instance] SupObject.lattice

instance : Category SupObject.{u} where
  Hom A B := {f : A.carrier → B.carrier // PreservesJoins f}
  id _ := ⟨fun x ↦ x, preservesJoins_id⟩
  comp f g := ⟨fun x ↦ g.val (f.val x), preservesJoins_comp f.property g.property⟩
  id_comp _ := Subtype.ext rfl
  comp_id _ := Subtype.ext rfl
  assoc _ _ _ := Subtype.ext rfl

end BondChecks.Revision

namespace BondChecks.Categorical
open CharacterizationsChecks CategoryTheory Lean.Order Lean.Order.PartialOrder
open Revision
open scoped Std.Internal.Order

noncomputable def conceptSup : ConceptContext.{u} ⥤ SupObject.{u} where
  obj C := ⟨C.obj.original.objects, C.obj.original.objectLattice⟩
  map {_C D} a := ⟨a.hom.obj,
    adjunction_preservesJoins (concept_target_adjunction a.hom D.property.1)⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

noncomputable def conceptSupPreimage {C D : ConceptContext.{u}}
    (f : conceptSup.obj C ⟶ conceptSup.obj D) : C ⟶ D :=
  ⟨⟨f.val, fun t ↦ C.obj.original.context.F (residual f.val (D.obj.original.context.G t)), by
    intro x t
    rw [C.obj.original.context.incidence_iff_le_G]
    change x ⊑ C.obj.original.context.c (residual f.val (D.obj.original.context.G t)) ↔ _
    rw [C.property.1]
    exact (preservesJoins_adjunction f.property x (D.obj.original.context.G t)).symm.trans
      (D.obj.original.context.incidence_iff_le_G _ _).symm⟩⟩

noncomputable def conceptSupFullyFaithful : conceptSup.{u}.FullyFaithful where
  preimage := conceptSupPreimage
  map_preimage _ := Subtype.ext rfl
  preimage_map {C D} a := by
    apply conceptClosed.hom_ext
    refine Info.ext ?_ ?_
    · rfl
    apply funext
    intro t
    change C.obj.original.context.F (residual a.hom.obj (D.obj.original.context.G t)) = _
    rw [residual_G a.hom.law]
    exact C.property.2 _

instance : conceptSup.{u}.Full := conceptSupFullyFaithful.full
instance : conceptSup.{u}.Faithful := conceptSupFullyFaithful.faithful

/-- A separate wrapper carries the order dual without changing the original order. -/
structure Reversed (A : SupObject.{u}) where
  val : A.carrier

noncomputable instance (A : SupObject.{u}) : Lean.Order.CompleteLattice (Reversed A) where
  rel x y := y.val ⊑ x.val
  rel_refl := rel_refl
  rel_trans := fun h k ↦ rel_trans k h
  rel_antisymm {x y} h k := by
    cases x; cases y
    exact congrArg Reversed.mk (rel_antisymm k h)
  has_sup S := ⟨⟨Lean.Order.inf (fun x ↦ S ⟨x⟩)⟩, by
    intro z
    change z.val ⊑ Lean.Order.inf (fun x ↦ S ⟨x⟩) ↔ _
    rw [Lean.Order.inf_spec]
    exact ⟨fun h y hy ↦ h y.val hy, fun h y hy ↦ h ⟨y⟩ hy⟩⟩

noncomputable def orderConcept (A : SupObject.{u}) : Context A.carrier (Reversed A) :=
  Context.ofGalois (fun x ↦ (⟨x⟩ : Reversed A)) Reversed.val (fun _ _ ↦ Iff.rfl)

theorem orderConcept_c (A : SupObject.{u}) (x : A.carrier) : (orderConcept A).c x = x := by
  unfold Context.c orderConcept
  rw [Context.ofGalois_F, Context.ofGalois_G]

theorem orderConcept_d (A : SupObject.{u}) (t : Reversed A) : (orderConcept A).d t = t := by
  unfold Context.d orderConcept
  rw [Context.ofGalois_G, Context.ofGalois_F]

noncomputable def supConcept (A : SupObject.{u}) : ConceptContext.{u} :=
  ⟨⟨ofContext (orderConcept A)⟩, orderConcept_c A, orderConcept_d A⟩

instance : conceptSup.{u}.EssSurj where
  mem_essImage A := ⟨supConcept A, ⟨Iso.refl A⟩⟩

instance : conceptSup.{u}.IsEquivalence where

noncomputable def conceptSupEquivalence : ConceptContext.{u} ≌ SupObject.{u} :=
  conceptSup.asEquivalence

noncomputable def bondSupEquivalence : LatticeContext.{u} ≌ SupObject.{u} :=
  bondConceptEquivalence.trans conceptSupEquivalence

noncomputable def classicalSupEquivalence : ClassicalContext.{u} ≌ SupObject.{u} :=
  classicalEquivalence.trans bondSupEquivalence

noncomputable def powerSupEquivalence : PowerContext.{u} ≌ SupObject.{u} :=
  powerEquivalence.symm.trans bondSupEquivalence

def classicalTerminalIsTerminal : Limits.IsTerminal classicalTerminal.{u} :=
  Limits.IsTerminal.ofUniqueHom classicalTerminalArrow
    (fun C _a ↦ (classicalTerminal_unique C).unique True.intro True.intro)

/-- Restrict both components to maps preserving every join, including the empty join. -/
structure JoinContext where
  original : LatticeContext.{u}

instance : Category JoinContext.{u} where
  Hom C D := {a : Info C.original.context D.original.context //
    PreservesJoins a.obj ∧ PreservesJoins a.attr}
  id C := ⟨Info.id C.original.context, preservesJoins_id, preservesJoins_id⟩
  comp a b := ⟨Info.comp b.val a.val,
    preservesJoins_comp (f := a.val.obj) (g := b.val.obj) a.property.1 b.property.1,
    preservesJoins_comp (f := b.val.attr) (g := a.val.attr) b.property.2 a.property.2⟩
  id_comp _ := Subtype.ext (Info.ext rfl rfl)
  comp_id _ := Subtype.ext (Info.ext rfl rfl)
  assoc _ _ _ := Subtype.ext (Info.ext rfl rfl)

def joinTerminal : JoinContext.{0} := ⟨singletonSource.original⟩

noncomputable def joinTerminalArrow (C : JoinContext.{0}) : C ⟶ joinTerminal := by
  let bot : C.original.attributes := Sup (fun _ ↦ False)
  refine ⟨⟨fun _ e ↦ Empty.elim e, fun _ ↦ bot, ?_⟩, ?_, ?_⟩
  · intro x t
    change C.original.context.incidence x bot ↔ True
    exact ⟨fun _ ↦ True.intro,
      fun _ ↦ C.original.context.join_right x (fun _ ↦ False) (fun _ h ↦ h.elim)⟩
  · intro S
    exact funext (fun e ↦ Empty.elim e)
  · intro S
    apply rel_antisymm
    · exact sup_le _ (fun _ h ↦ h.elim)
    · exact sup_le _ (fun _ ⟨_, _, he⟩ ↦ he ▸ rel_refl)

theorem joinTerminal_unique (C : JoinContext.{0}) : ∃! (_ : C ⟶ joinTerminal), True := by
  refine ⟨joinTerminalArrow C, True.intro, fun a _ ↦ ?_⟩
  apply Subtype.ext
  refine Info.ext ?_ ?_
  · exact funext (fun x ↦ funext (fun e ↦ Empty.elim e))
  · apply funext
    intro t
    have he := a.property.2 (fun _ ↦ False)
    have ht : t = Sup (fun _ ↦ False) := funext (fun e ↦ Empty.elim e)
    rw [ht]
    change a.val.attr (Sup (fun _ ↦ False)) = Sup (fun _ ↦ False)
    rw [he]
    apply sup_congr
    intro x
    exact ⟨fun ⟨_, h, _⟩ ↦ h.elim, fun h ↦ h.elim⟩

noncomputable def joinTerminalIsTerminal : Limits.IsTerminal joinTerminal :=
  Limits.IsTerminal.ofUniqueHom joinTerminalArrow
    (fun C _a ↦ (joinTerminal_unique C).unique True.intro True.intro)

end BondChecks.Categorical
