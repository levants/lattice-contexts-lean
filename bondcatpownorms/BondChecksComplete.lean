module

public import BondChecksCategory
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal

/-!
# Complete categorical and negative statements

This root module adds the concept-context adjoint equivalence, quotient universal
property, strict transpose functors, and exact counterexamples to the earlier core.
-/

@[expose] public section

universe u v w x
namespace BondChecks.Categorical
open CharacterizationsChecks CategoryTheory
open scoped Std.Internal.Order

/-- The fixed universal source has two attributes and one object. -/
def universalSourceObject : FunctionalContext.{0} := ⟨ofContext universalSource⟩

/-- Uniqueness of incoming morphisms is the terminal-object property. -/
def TerminalObject (T : FunctionalContext.{0}) : Prop := ∀ C, ∃! (_ : C ⟶ T), True

theorem no_terminal_object (T : FunctionalContext.{0}) : ¬ TerminalObject T := by
  intro h
  obtain ⟨a, b, hab⟩ := no_terminal_candidate T.original.context
  obtain ⟨f, _, hf⟩ := h universalSourceObject
  exact hab ((hf a True.intro).trans (hf b True.intro).symm)

theorem no_hasTerminal : ¬ Limits.HasTerminal FunctionalContext.{0} := by
  intro h
  obtain ⟨a, b, hab⟩ := no_terminal_candidate
    (Limits.terminal FunctionalContext.{0}).original.context
  exact hab (Limits.terminalIsTerminal.hom_ext
    (show universalSourceObject ⟶ Limits.terminal FunctionalContext.{0} from a)
    (show universalSourceObject ⟶ Limits.terminal FunctionalContext.{0} from b))

theorem not_complete : ¬ Limits.HasLimits FunctionalContext.{0} := by
  intro h
  exact no_hasTerminal inferInstance

/-- Total incidence is a Galois ideal on every pair of complete lattices. -/
def totalContext {A B : Type} [Lean.Order.CompleteLattice A] [Lean.Order.CompleteLattice B] :
    Context A B where
  incidence _ _ := True
  lower_left _ _ := True.intro
  lower_right _ _ := True.intro
  join_left _ _ _ := True.intro
  join_right _ _ _ := True.intro

def singletonSource : FunctionalContext.{0} :=
  ⟨ofContext (totalContext (A := Empty → Prop) (B := Empty → Prop))⟩

def twoPointTarget : FunctionalContext.{0} :=
  ⟨ofContext (totalContext (A := Unit → Prop) (B := Empty → Prop))⟩

def nonFullPowerArrow : powerInfo.obj singletonSource ⟶ powerInfo.obj twoPointTarget :=
  ObjectProperty.homMk {
    obj := fun _ _ ↦ True
    attr := fun _ _ ↦ True
    law := fun _ _ ↦ ⟨fun _ _ _ _ _ ↦ True.intro, fun _ _ _ _ _ ↦ True.intro⟩ }

/-- The very same arrow maps a singleton to the whole two-point object carrier. -/
theorem nonFullPowerArrow_singleton (b : Unit → Prop) :
    nonFullPowerArrow.hom.obj (fun a ↦ a = (fun _ ↦ False)) b := True.intro

/--
Non-fullness now quantifies over the actual Mathlib functor and lattice-ordered base contexts.
-/
theorem powerInfo_not_full : ¬ powerInfo.{0}.Full := by
  intro h
  obtain ⟨a, ha⟩ := h.map_surjective nonFullPowerArrow
  have he := congrArg (fun m ↦ m.hom.obj (fun _ ↦ False) (fun _ ↦ False)) ha
  change image a.obj (fun _ ↦ False) (fun _ ↦ False) = True at he
  have hm := Eq.mpr he True.intro
  exact hm.elim (fun _ hx ↦ hx.1)

/-- Converting the two typed infomorphism structures adds no hypotheses. -/
def toCompanion {X : Type u} {U : Type v} {Y : Type w} {V : Type x}
    [Lean.Order.CompleteLattice X] [Lean.Order.CompleteLattice U]
    [Lean.Order.CompleteLattice Y] [Lean.Order.CompleteLattice V]
    {I : Context X U} {J : Context Y V} (a : Info I J) : Hom I J := ⟨a.obj, a.attr, a.law⟩

def fromCompanion {X : Type u} {U : Type v} {Y : Type w} {V : Type x}
    [Lean.Order.CompleteLattice X] [Lean.Order.CompleteLattice U]
    [Lean.Order.CompleteLattice Y] [Lean.Order.CompleteLattice V]
    {I : Context X U} {J : Context Y V} (a : Hom I J) : Info I J := ⟨a.obj, a.attr, a.law⟩

theorem kernel_iff {X : Type u} {U : Type v} {Y : Type w} {V : Type x}
    [Lean.Order.CompleteLattice X] [Lean.Order.CompleteLattice U]
    [Lean.Order.CompleteLattice Y] [Lean.Order.CompleteLattice V]
    {I : Context X U} {J : Context Y V} (a b : Info I J) :
    a.induced = b.induced ↔ Hom.Equivalent (toCompanion a) (toCompanion b) := by
  rw [Info.induced_eq_iff_normalize_eq]
  exact ⟨fun h ↦ ⟨fun a ↦ congrArg (fun f ↦ f.obj a) h,
    fun t ↦ congrArg (fun f ↦ f.attr t) h⟩,
    fun ⟨hf, hg⟩ ↦ Info.ext (funext hf) (funext hg)⟩

noncomputable def toCompanionQ {X U Y V : Type u}
    [Lean.Order.CompleteLattice X] [Lean.Order.CompleteLattice U]
    [Lean.Order.CompleteLattice Y] [Lean.Order.CompleteLattice V]
    {I : Context X U} {J : Context Y V} (a : Info.QHom I J) : Hom.QHom I J :=
  Quotient.liftOn a (fun a ↦ Hom.quotient (toCompanion a))
    (fun a b h ↦ Quotient.sound ((kernel_iff a b).mp h))

noncomputable def fromCompanionQ {X U Y V : Type u}
    [Lean.Order.CompleteLattice X] [Lean.Order.CompleteLattice U]
    [Lean.Order.CompleteLattice Y] [Lean.Order.CompleteLattice V]
    {I : Context X U} {J : Context Y V} (a : Hom.QHom I J) : Info.QHom I J :=
  Quotient.liftOn a (fun a ↦ Quotient.mk _ (fromCompanion a))
    (fun a b h ↦ Quotient.sound ((kernel_iff (fromCompanion a) (fromCompanion b)).mpr h))

theorem from_to_q {X U Y V : Type u}
    [Lean.Order.CompleteLattice X] [Lean.Order.CompleteLattice U]
    [Lean.Order.CompleteLattice Y] [Lean.Order.CompleteLattice V]
    {I : Context X U} {J : Context Y V} (a : Info.QHom I J) :
    fromCompanionQ (toCompanionQ a) = a := by
  refine Quotient.inductionOn a ?_
  intro a
  rfl

theorem to_from_q {X U Y V : Type u}
    [Lean.Order.CompleteLattice X] [Lean.Order.CompleteLattice U]
    [Lean.Order.CompleteLattice Y] [Lean.Order.CompleteLattice V]
    {I : Context X U} {J : Context Y V} (a : Hom.QHom I J) :
    toCompanionQ (fromCompanionQ a) = a := by
  refine Quotient.inductionOn a ?_
  intro a
  rfl

theorem toCompanionQ_injective {C D : QuotientContext.{u}} {a b : C ⟶ D}
    (h : toCompanionQ a = toCompanionQ b) : a = b :=
  (from_to_q a).symm.trans ((congrArg fromCompanionQ h).trans (from_to_q b))

theorem toCompanionQ_comp {C D E : QuotientContext.{u}} (a : C ⟶ D) (b : D ⟶ E) :
    toCompanionQ (a ≫ b) = Hom.quotientComp (toCompanionQ b) (toCompanionQ a) := by
  refine Quotient.inductionOn₂ a b ?_
  intro a b
  rfl

end BondChecks.Categorical

namespace BondChecks.Categorical
open CharacterizationsChecks CategoryTheory

/-- The full subcategory of functional contexts whose two closures are identities. -/
def conceptClosed : ObjectProperty FunctionalContext.{v} :=
  fun C ↦ (∀ a, C.original.context.c a = a) ∧ ∀ t, C.original.context.d t = t
abbrev ConceptContext := conceptClosed.FullSubcategory

def conceptInfoInclusion : ConceptContext.{v} ⥤ FunctionalContext.{v} := conceptClosed.ι

noncomputable def quotientConceptEndofunctor : QuotientContext.{v} ⥤ FunctionalContext.{v} where
  obj C := ⟨ofContext C.original.context.concept⟩
  map a := fromCompanion (Hom.quotientMap (toCompanionQ a))
  map_id C := congrArg fromCompanion (Hom.map_id C.original.context)
  map_comp a b := by
    rw [toCompanionQ_comp]
    exact congrArg fromCompanion (Hom.quotientMap_comp (toCompanionQ a) (toCompanionQ b))

noncomputable def quotientConcept : QuotientContext.{v} ⥤ ConceptContext.{v} :=
  conceptClosed.lift quotientConceptEndofunctor
    (fun C ↦ ⟨C.original.context.concept_c, C.original.context.concept_d⟩)

noncomputable def conceptQuotientInclusion : ConceptContext.{v} ⥤ QuotientContext.{v} :=
  conceptInfoInclusion ⋙ quotientFunctor

noncomputable def conceptUnit :
    𝟭 QuotientContext.{v} ≅ quotientConcept ⋙ conceptQuotientInclusion :=
  NatIso.ofComponents (fun C ↦ {
    hom := Quotient.mk _ (fromCompanion (Hom.retract C.original.context))
    inv := Quotient.mk _ (fromCompanion (Hom.sectionMap C.original.context))
    hom_inv_id := by
      apply toCompanionQ_injective
      exact (Hom.quotient_retraction_inverse C.original.context).2
    inv_hom_id := by
      apply toCompanionQ_injective
      exact (Hom.quotient_retraction_inverse C.original.context).1 }) (by
        intro C D a
        apply toCompanionQ_injective
        refine Quotient.inductionOn a ?_
        intro f
        exact Hom.quotient_unit_natural (toCompanion f))

noncomputable def conceptCounit :
    conceptQuotientInclusion.{v} ⋙ quotientConcept ≅ 𝟭 ConceptContext :=
  NatIso.ofComponents (fun C ↦ conceptClosed.isoMk {
    hom := fromCompanion (Hom.sectionMap C.obj.original.context)
    inv := fromCompanion (Hom.retract C.obj.original.context)
    hom_inv_id := congrArg fromCompanion (Hom.retract_section C.obj.original.context)
    inv_hom_id := congrArg fromCompanion (Hom.section_retract_eq_of_closed
      C.obj.original.context C.property.1 C.property.2) }) (by
        intro C D a
        apply ObjectProperty.hom_ext
        exact congrArg fromCompanion (Hom.counit_natural D.property.1 (toCompanion a.hom)))

/-- The concept quotient is an actual Mathlib adjoint equivalence with the displayed components. -/
noncomputable def quotientConceptEquivalence : QuotientContext.{v} ≌ ConceptContext.{v} where
  functor := quotientConcept
  inverse := conceptQuotientInclusion
  unitIso := conceptUnit
  counitIso := conceptCounit
  functor_unitIso_comp C := by
    apply ObjectProperty.hom_ext
    exact congrArg fromCompanion (Hom.quotient_first_triangle C.original.context)

noncomputable def bondConceptEquivalence : LatticeContext.{v} ≌ ConceptContext.{v} :=
  quotientBondEquivalence.symm.trans quotientConceptEquivalence

noncomputable def bondConceptAdjunction : bondConceptEquivalence.{v}.functor ⊣
    bondConceptEquivalence.inverse := bondConceptEquivalence.toAdjunction

/-- The equivalence acts by the exact canonical object component stated in Corollary 10.2. -/
theorem bondConcept_object_component {C D : LatticeContext.{v}} (R : C ⟶ D)
    (a : C.context.Extent) :
    ((bondConceptEquivalence.functor.map R).hom.obj a).val = R.representative.obj a.val := by
  change D.context.c (D.context.G (R.rel.F a.val)) = D.context.G (R.rel.F a.val)
  exact D.context.GFG _

theorem bondConcept_attribute_component {C D : LatticeContext.{v}} (R : C ⟶ D)
    (t : D.context.Intent) :
    ((bondConceptEquivalence.functor.map R).hom.attr t).val = R.representative.attr t.val := by
  change C.context.d (C.context.F (R.rel.G t.val)) = C.context.F (R.rel.G t.val)
  exact C.context.FGF _

def closedBondProperty : ObjectProperty LatticeContext.{v} :=
  fun C ↦ (∀ a, C.context.c a = a) ∧ ∀ t, C.context.d t = t
abbrev ConceptBondContext := closedBondProperty.FullSubcategory

noncomputable def conceptInfoToBond : ConceptContext.{v} ⥤ ConceptBondContext.{v} where
  obj C := ⟨C.obj.original, C.property⟩
  map a := ObjectProperty.homMk a.hom.induced
  map_id C := closedBondProperty.hom_ext (Info.induced_id C.obj.original.context)
  map_comp a b := closedBondProperty.hom_ext (Info.induced_comp b.hom a.hom)

noncomputable def conceptBondToInfo : ConceptBondContext.{v} ⥤ ConceptContext.{v} where
  obj C := ⟨⟨C.obj⟩, C.property⟩
  map R := ObjectProperty.homMk R.hom.representative
  map_id C := by
    apply ObjectProperty.hom_ext
    exact Info.ext (funext C.property.1) (funext C.property.2)
  map_comp R Q := conceptClosed.hom_ext (Bond.representative_comp Q.hom R.hom)

theorem concept_bond_info_strict_inverse :
    conceptInfoToBond.{v} ⋙ conceptBondToInfo = 𝟭 ConceptContext := by
  refine Functor.hext (fun C ↦ by cases C with | mk C h => cases C; rfl) ?_
  intro C D a
  apply heq_of_eq
  apply ObjectProperty.hom_ext
  change a.hom.induced.representative = a.hom
  rw [Bond.representative_induced]
  exact (Info.normalized_iff a.hom).mp ⟨fun _ ↦ D.property.1 _, fun _ ↦ C.property.2 _⟩

theorem concept_info_bond_strict_inverse :
    conceptBondToInfo.{v} ⋙ conceptInfoToBond = 𝟭 ConceptBondContext := by
  refine Functor.hext (fun C ↦ by cases C; rfl) ?_
  intro C D R
  apply heq_of_eq
  exact closedBondProperty.hom_ext (Bond.induced_representative R.hom)

end BondChecks.Categorical

namespace BondChecks.Categorical
open CharacterizationsChecks CategoryTheory
universe t

def transposeObject (C : LatticeContext.{t}) : LatticeContext.{t} := ofContext C.context.transpose

theorem transposeObject_twice (C :
    LatticeContext.{t}) : transposeObject (transposeObject C) = C := rfl

noncomputable def bondTranspose : LatticeContext.{t}ᵒᵖ ⥤ LatticeContext.{t} where
  obj C := transposeObject C.unop
  map R := R.unop.transpose
  map_id _ := rfl
  map_comp R Q := Bond.transpose_comp R.unop Q.unop

theorem bondTranspose_inverse_one :
    bondTranspose.{t} ⋙ bondTranspose.rightOp = 𝟭 LatticeContextᵒᵖ := by
  refine Functor.hext (fun _ ↦ rfl) ?_
  intro C D R
  exact heq_of_eq (congrArg Quiver.Hom.op (Bond.transpose_twice R.unop))

theorem bondTranspose_inverse_two :
    bondTranspose.{t}.rightOp ⋙ bondTranspose = 𝟭 LatticeContext := by
  refine Functor.hext (fun _ ↦ rfl) ?_
  intro C D R
  exact heq_of_eq (Bond.transpose_twice R)

noncomputable def bondTransposeUnit :
    𝟭 LatticeContext.{t}ᵒᵖ ≅ bondTranspose ⋙ bondTranspose.rightOp :=
  NatIso.ofComponents (fun C ↦ Iso.refl C) (by
    intro C D R
    exact congrArg (fun f : D.unop ⟶ C.unop ↦ f.op)
      ((Bond.comp_id R.unop).trans
        ((Bond.transpose_twice R.unop).symm.trans (Bond.id_comp _).symm)))

noncomputable def bondTransposeCounit :
    bondTranspose.{t}.rightOp ⋙ bondTranspose ≅ 𝟭 LatticeContext :=
  NatIso.ofComponents (fun C ↦ Iso.refl C) (by
    intro C D R
    exact (Bond.id_comp _).trans ((Bond.transpose_twice R).trans (Bond.comp_id R).symm))

noncomputable def bondSelfDuality : LatticeContext.{t}ᵒᵖ ≌ LatticeContext.{t} where
  functor := bondTranspose
  inverse := bondTranspose.rightOp
  unitIso := bondTransposeUnit
  counitIso := bondTransposeCounit
  functor_unitIso_comp C := by
    change Bond.comp (Bond.id (transposeObject C.unop).context)
      (Bond.id (transposeObject C.unop).context) = Bond.id _
    exact Bond.id_comp _

def infoTranspose : FunctionalContext.{t}ᵒᵖ ⥤ FunctionalContext.{t} where
  obj C := ⟨transposeObject C.unop.original⟩
  map a := a.unop.transpose
  map_id _ := rfl
  map_comp _ _ := rfl

theorem infoTranspose_inverse_one :
    infoTranspose.{t} ⋙ infoTranspose.rightOp = 𝟭 FunctionalContextᵒᵖ := by
  refine Functor.hext (fun _ ↦ rfl) ?_
  intro C D a
  exact heq_of_eq (congrArg Quiver.Hom.op (Info.transpose_twice a.unop))

theorem infoTranspose_inverse_two :
    infoTranspose.{t}.rightOp ⋙ infoTranspose = 𝟭 FunctionalContext := by
  refine Functor.hext (fun _ ↦ rfl) ?_
  intro C D a
  exact heq_of_eq (Info.transpose_twice a)

def infoTransposeUnit : 𝟭 FunctionalContext.{t}ᵒᵖ ≅ infoTranspose ⋙ infoTranspose.rightOp :=
  NatIso.ofComponents (fun C ↦ Iso.refl C) (by
    intro C D a
    exact congrArg (fun f : D.unop ⟶ C.unop ↦ f.op) (Info.ext rfl rfl))

def infoTransposeCounit : infoTranspose.{t}.rightOp ⋙ infoTranspose ≅ 𝟭 FunctionalContext :=
  NatIso.ofComponents (fun C ↦ Iso.refl C) (by
    intro C D a
    exact Info.ext rfl rfl)

def infoSelfDuality : FunctionalContext.{t}ᵒᵖ ≌ FunctionalContext.{t} where
  functor := infoTranspose
  inverse := infoTranspose.rightOp
  unitIso := infoTransposeUnit
  counitIso := infoTransposeCounit
  functor_unitIso_comp _ := Info.ext rfl rfl

noncomputable def powerSelfDuality : PowerContext.{t}ᵒᵖ ≌ PowerContext.{t} :=
  powerEquivalence.symm.op.trans (bondSelfDuality.trans powerEquivalence)

noncomputable def classicalSelfDuality : ClassicalContext.{t}ᵒᵖ ≌ ClassicalContext.{t} :=
  classicalEquivalence.op.trans (bondSelfDuality.trans classicalEquivalence.symm)

/-- Normalized arrows use ordinary composition but closure pairs as identities. -/
structure NormalContext where
  original : LatticeContext.{t}

noncomputable instance : Category NormalContext.{t} where
  Hom C D := {a : Info C.original.context D.original.context // a.Normalized}
  id C := ⟨(Info.id C.original.context).normalize, Info.normalize_normalized _⟩
  comp a b := ⟨Info.comp b.val a.val, Info.normalized_comp a.property b.property⟩
  id_comp a := Subtype.ext (Info.normalized_identity_right a.property)
  comp_id a := Subtype.ext (Info.normalized_identity_left a.property)
  assoc _ _ _ := Subtype.ext (Info.ext rfl rfl)

noncomputable def normalBonds : NormalContext.{t} ⥤ LatticeContext.{t} where
  obj C := C.original
  map a := a.val.induced
  map_id C := by
    have he := congrArg Info.induced (Bond.representative_induced (Info.id C.original.context))
    rw [Bond.induced_representative, Info.induced_id] at he
    exact he.symm
  map_comp a b := Info.induced_comp b.val a.val

noncomputable def bondsNormal : LatticeContext.{t} ⥤ NormalContext.{t} where
  obj C := ⟨C⟩
  map R := ⟨R.representative, R.representative_normalized⟩
  map_id _ := Subtype.ext (Info.ext rfl rfl)
  map_comp R Q := Subtype.ext (Bond.representative_comp Q R)

theorem normal_bond_inverse : normalBonds.{t} ⋙ bondsNormal = 𝟭 NormalContext := by
  refine Functor.hext (fun _ ↦ rfl) ?_
  intro C D a
  apply heq_of_eq
  apply Subtype.ext
  change a.val.induced.representative = a.val
  rw [Bond.representative_induced]
  exact (Info.normalized_iff a.val).mp a.property

theorem bond_normal_inverse : bondsNormal.{t} ⋙ normalBonds = 𝟭 LatticeContext := by
  refine Functor.hext (fun _ ↦ rfl) ?_
  intro C D R
  exact heq_of_eq (Bond.induced_representative R)

end BondChecks.Categorical

namespace BondChecks.Categorical
open CharacterizationsChecks CategoryTheory
universe z

/-- Every kernel-invariant functor has the specified quotient factor. -/
noncomputable def quotientFactor {D : Type z} [Category D]
    (F : FunctionalContext.{0} ⥤ D)
    (hF :
    ∀ {C E : FunctionalContext.{0}} (a b : C ⟶ E), a.induced = b.induced → F.map a = F.map b) :
    QuotientContext.{0} ⥤ D where
  obj C := F.obj ⟨C.original⟩
  map {X Y} a := Quotient.liftOn a
    (fun a ↦ F.map (X := ⟨X.original⟩) (Y := ⟨Y.original⟩) a)
    (fun a b h ↦ hF (C := ⟨X.original⟩) (E := ⟨Y.original⟩) a b h)
  map_id C := F.map_id ⟨C.original⟩
  map_comp {X Y Z} a b := by
    refine Quotient.inductionOn₂ a b ?_
    intro a b
    exact F.map_comp (X := ⟨X.original⟩) (Y := ⟨Y.original⟩) (Z := ⟨Z.original⟩) a b

theorem quotient_factorization {D : Type z} [Category D] (F : FunctionalContext.{0} ⥤ D)
    (hF :
    ∀ {C E : FunctionalContext.{0}} (a b : C ⟶ E), a.induced = b.induced → F.map a = F.map b) :
    quotientFunctor ⋙ quotientFactor F hF = F := by
  refine Functor.hext (fun _ ↦ rfl) ?_
  intro C E a
  rfl

/-- Uniqueness on every quotient hom-set, for arbitrary codomain data. -/
theorem quotient_hom_universal {C D : FunctionalContext.{0}} {A : Sort z}
    (f : (C ⟶ D) → A)
    (hf : ∀ a b, a.induced = b.induced → f a = f b) :
    ∃! g : Info.QHom C.original.context D.original.context → A,
      ∀ a, g (Quotient.mk _ a) = f a := by
  refine ⟨Quotient.lift f hf, fun _ ↦ rfl, ?_⟩
  intro g hg
  apply funext
  intro q
  refine Quotient.inductionOn q ?_
  intro a
  exact hg a

def classicalExampleSource : ClassicalContext.{0} := ⟨Unit, Unit, fun _ _ ↦ False⟩
def classicalExampleTarget : ClassicalContext.{0} := ⟨Bool, Bool, fun a t ↦ a = t⟩

noncomputable def classicalExampleBond : classicalExampleSource ⟶ classicalExampleTarget where
  rel _ _ := True
  row_closed a := by
    rw [raw_d]
    exact funext (fun t ↦ propext (classical_counterexample_closed.1 t))
  col_closed t := by
    rw [raw_c]
    exact funext (fun a ↦ propext (classical_counterexample_closed.2 a))

/-- The earlier empty-incidence example also admits no representative. -/
theorem classical_example_no_representative :
    ¬ ∃ a : PointInfo classicalExampleSource.incidence classicalExampleTarget.incidence,
      ∀ x t, classicalExampleTarget.incidence (a.obj x) t ↔ classicalExampleBond.rel x t := by
  intro ⟨a, h⟩
  exact classical_nonrepresentability ⟨a.obj, fun t ↦ (h () t).mpr True.intro⟩

/-! ### Example 7.10: a column witness does not supply a row witness

Keep the empty-incidence case above as a regression test. In the revised
source, false denotes c and true denotes d. In the diagonal target they
denote x and y on objects, a and b on attributes. -/

/-- A single object has attribute c alone. -/
def rowTestSource : ClassicalContext.{0} :=
  ⟨Unit, Bool, fun _ u ↦ false = u⟩

/-- Mapping the object to x and the attributes a,b to c,d is possible. -/
def rowTestPoint : PointInfo rowTestSource.incidence classicalExampleTarget.incidence :=
  ⟨fun _ ↦ false, fun t ↦ t, fun _ _ ↦ Iff.rfl⟩

/-- The point map induces the proper row {a}. -/
theorem rowTestPoint_row (t : Bool) :
    classicalExampleTarget.incidence (rowTestPoint.obj ()) t ↔ t = false :=
  eq_comm

open scoped Std.Internal.Order

/-- In the power context the empty object set realizes the full row. -/
theorem rowTestBond_power_witness :
    (power classicalExampleTarget.incidence).G (fun _ ↦ True) = (fun _ ↦ False) ∧
    (power classicalExampleTarget.incidence).F (fun _ ↦ False) = (fun _ ↦ True) := by
  rw [power_G, power_F]
  constructor
  · funext y
    apply propext
    exact ⟨fun h ↦ classical_nonrepresentability
      ⟨fun _ ↦ y, fun t ↦ h t trivial⟩, fun h ↦ h.elim⟩
  · funext t
    exact propext ⟨fun _ ↦ trivial, fun _ _ h ↦ h.elim⟩

/-- The full row is closed. Both columns are the source column of c. -/
noncomputable def rowTestBond : rowTestSource ⟶ classicalExampleTarget where
  rel _ _ := True
  row_closed _ := by
    rw [raw_d]
    exact funext (fun t ↦ propext (classical_counterexample_closed.1 t))
  col_closed _ := by
    rw [raw_c]
    exact funext (fun a ↦ propext ⟨fun _ ↦ trivial, fun _ u h ↦ h a trivial⟩)

/-- The same attribute c represents each of the two bond columns. -/
theorem rowTestBond_columns (t : Bool) (a : Unit) :
    rowTestBond.rel a t ↔ rowTestSource.incidence a false :=
  ⟨fun _ ↦ rfl, fun _ ↦ trivial⟩

/-- Neither diagonal target row contains both attributes. -/
theorem rowTestBond_no_representative :
    ¬ ∃ a : PointInfo rowTestSource.incidence classicalExampleTarget.incidence,
      ∀ x t, classicalExampleTarget.incidence (a.obj x) t ↔ rowTestBond.rel x t := by
  intro ⟨a, h⟩
  exact classical_nonrepresentability ⟨a.obj, fun t ↦ (h () t).mpr trivial⟩

/-! ### Ambient joins after Proposition 7.9 -/

/-- With total incidence the normalized identity sends every object to top. -/
theorem total_identity_top (A : Unit → Prop) :
    (Bond.id (totalContext (A := Unit → Prop) (B := Unit → Prop))).representative.obj A =
      (fun _ ↦ True) := by
  let I := totalContext (A := Unit → Prop) (B := Unit → Prop)
  have h := (I.incidence_iff_le_G (fun _ ↦ True) (I.F A)).mp True.intro
  exact funext (fun x ↦ propext ⟨fun _ ↦ trivial, h x⟩)

/-- On the two-element powerset the empty join therefore fails to be preserved. -/
theorem total_identity_not_preservesJoins :
    ¬ PreservesJoins
      (Bond.id (totalContext (A := Unit → Prop) (B := Unit → Prop))).representative.obj := by
  intro h
  have he := h (fun _ ↦ False)
  rw [total_identity_top] at he
  have hm := congrFun he ()
  obtain ⟨_, ⟨_, hf, _⟩, _⟩ := (sup_predicate _ ()).mp (hm.mp trivial)
  exact hf

end BondChecks.Categorical

namespace BondChecks.Categorical
open CharacterizationsChecks CategoryTheory
universe p q r s

variable {X : Type p} {U : Type q} {Y : Type r} {V : Type s}
variable [Lean.Order.CompleteLattice X] [Lean.Order.CompleteLattice U]
variable [Lean.Order.CompleteLattice Y] [Lean.Order.CompleteLattice V]

theorem transposed_F (I : Context X U) (u : U) : I.transpose.F u = I.G u := rfl
theorem transposed_G (I : Context X U) (a : X) : I.transpose.G a = I.F a := rfl
theorem transposed_c (I : Context X U) (u : U) : I.transpose.c u = I.d u := rfl
theorem transposed_d (I : Context X U) (a : X) : I.transpose.d a = I.c a := rfl

theorem context_ext {A : Context X U} {B : Context X U}
    (h : ∀ x u, A.incidence x u ↔ B.incidence x u) : A = B := by
  have he := funext (fun x ↦ funext (fun u ↦ propext (h x u)))
  cases A; cases B; cases he; rfl

abbrev DualRelations (I : Context X U) (J : Context Y V) :=
  {R : Context X Y // IsDualBond I J R}

instance (I : Context X U) (J : Context Y V) : PartialOrder (DualRelations I J) where
  le R Q := ∀ x y, R.val.incidence x y → Q.val.incidence x y
  le_refl _ _ _ h := h
  le_trans _ _ _ h k _ _ hx := k _ _ (h _ _ hx)
  le_antisymm _ _ h k := Subtype.ext (context_ext (fun x y ↦ ⟨h x y, k x y⟩))

/-- Corollary 13.3 as an actual order isomorphism, not just preservation of the bond predicate. -/
def dualTransposeOrderIso (I : Context X U) (J : Context Y V) :
    DualRelations I J ≃o DualRelations J I where
  toFun R := ⟨R.val.transpose, (dual_bond_symmetry R.val).mp R.property⟩
  invFun R := ⟨R.val.transpose, (dual_bond_symmetry R.val).mp R.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := by
    intro R Q
    exact ⟨fun h x y hx ↦ h y x hx, fun h y x hx ↦ h x y hx⟩

theorem powerInfo_faithful : powerInfo.{p}.Faithful := inferInstance

noncomputable instance : inducedBond.{p}.Full where
  map_surjective R := ⟨R.representative, Bond.induced_representative R⟩

theorem inducedBond_full : inducedBond.{p}.Full := inferInstance

end BondChecks.Categorical

namespace BondChecks
open CharacterizationsChecks Lean.Order
open scoped Std.Internal.Order
universe a b c d
variable {X : Type a} {U : Type b} {Y : Type c} {V : Type d}
variable [Lean.Order.CompleteLattice X] [Lean.Order.CompleteLattice U]
variable [Lean.Order.CompleteLattice Y] [Lean.Order.CompleteLattice V]
variable {I : Context X U} {J : Context Y V}

noncomputable def conceptPairLeft (R : Bond I J) (a : I.Concept) : J.Concept :=
  J.toConcept (bondLeft R (I.toExtent a))

noncomputable def conceptPairRight (R : Bond I J) (b : J.Concept) : I.Concept :=
  I.toConcept (bondRight R (J.toExtent b))

theorem conceptPairLeft_formula (R : Bond I J) (a : I.Concept) :
    (conceptPairLeft R a).extent = J.G (R.rel.F a.extent) ∧
    (conceptPairLeft R a).intent = R.rel.F a.extent :=
  ⟨rfl, R.row_closed _⟩

theorem conceptPairRight_formula (R : Bond I J) (b : J.Concept) :
    (conceptPairRight R b).extent = R.rel.G b.intent ∧
    (conceptPairRight R b).intent = I.F (R.rel.G b.intent) := by
  change R.rel.G (J.F b.extent) = R.rel.G b.intent ∧
    I.F (R.rel.G (J.F b.extent)) = I.F (R.rel.G b.intent)
  rw [b.intent_eq]
  exact ⟨rfl, rfl⟩

theorem conceptPair_adjunction (R : Bond I J) (a : I.Concept) (b : J.Concept) :
    (conceptPairLeft R a).extent ⊑ b.extent ↔
    a.extent ⊑ (conceptPairRight R b).extent :=
  bond_concept_adjunction R (I.toExtent a) (J.toExtent b)

end BondChecks
