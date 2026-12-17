module

public import ScaleChecks.Basic
public import BondChecksRevision

/-!
# Normalization, exact functions and the bond quotient

In Sections 6 and 7 the two quotients keep the objects unchanged. We construct the
quotient hom-sets and check composition on arbitrary representatives. For concept
contexts the comparison with complete lattices uses the existing equivalences from
the bond project, with the map on each hom-set identified here.
-/

@[expose] public section
noncomputable section
universe u v w x y z

namespace ScaleChecks.Comparison
open CharacterizationsChecks BondChecks BondChecks.Categorical Lean.Order Lean.Order.PartialOrder
open scoped Std.Internal.Order

variable {X : Type u} {U : Type v} {Y : Type w} {V : Type x} {Z : Type y} {W : Type z}
variable [Lean.Order.CompleteLattice X] [Lean.Order.CompleteLattice U]
variable [Lean.Order.CompleteLattice Y] [Lean.Order.CompleteLattice V]
variable [Lean.Order.CompleteLattice Z] [Lean.Order.CompleteLattice W]
variable {I : Context X U} {J : Context Y V} {K : Context Z W}

/-- Exact arrows, identified by their underlying functions. -/
abbrev Arrow (I : Context X U) (J : Context Y V) := {f : X → Y // Scale I J f}

/-- Identity scale measure. -/
def one (I : Context X U) : Arrow I I := ⟨id, scale_id I⟩

/-- Ordinary composition. -/
def compose (g : Arrow J K) (f : Arrow I J) : Arrow I K :=
  ⟨g.val ∘ f.val, g.property.comp f.property⟩

/-- Forget the companion. -/
def forget (a : Info I J) : Arrow I J :=
  ⟨a.obj, (scale_iff_info _ _ _).mpr ⟨a.attr, a.law⟩⟩

/-- The canonical companion provides a section on hom-sets. -/
def complete (f : Arrow I J) : Info I J :=
  ⟨f.val, companion I J f.val,
    completion_sufficient ((object_completion_iff _ _ _).mp
      ((scale_iff_info _ _ _).mp f.property))⟩

/-- Fullness of U. -/
theorem forget_complete (f : Arrow I J) : forget (complete f) = f := rfl

/-- The companion of the identity is the intent closure. -/
theorem complete_one (I : Context X U) : (complete (one I)).attr = I.d :=
  funext (companion_eq_normalization (Info.id I).law)

/-- U preserves the identity. -/
theorem forget_id (I : Context X U) : forget (Info.id I) = one I := rfl

/-- U preserves composition. -/
theorem forget_comp (b : Info J K) (a : Info I J) :
    forget (Info.comp b a) = compose (forget b) (forget a) := rfl

/-- Equality of object components is a congruence. -/
theorem object_congruence {a a' : Info I J} {b b' : Info J K}
    (ha : a.obj = a'.obj) (hb : b.obj = b'.obj) :
    (Info.comp b a).obj = (Info.comp b' a').obj := by
  change b.obj ∘ a.obj = b'.obj ∘ a'.obj
  rw [ha, hb]

/-- The kernel equivalence for the two quotients. -/
def kerOf {A : Type u} {B : Type v} (f : A → B) : Setoid A where
  r a b := f a = f b
  iseqv := ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩

/-- Object-component quotient, equation object-component-quotient. -/
def objectQuotient (I : Context X U) (J : Context Y V) :
    Quotient (kerOf (fun a : Info I J ↦ a.obj)) ≃ Arrow I J where
  toFun := Quotient.lift forget (fun _ _ h ↦ Subtype.ext h)
  invFun := fun f ↦ Quotient.mk _ (complete f)
  left_inv q := Quotient.inductionOn q (fun _ ↦ Quotient.sound rfl)
  right_inv := forget_complete

/-- The identity class maps to the exact identity. -/
theorem objectQuotient_id (I : Context X U) :
    objectQuotient I I (Quotient.mk _ (Info.id I)) = one I := rfl

/-- The quotient composition descends from composition of the two components. -/
def objectComp (b : Quotient (kerOf (fun a : Info J K ↦ a.obj)))
    (a : Quotient (kerOf (fun a : Info I J ↦ a.obj))) :
    Quotient (kerOf (fun a : Info I K ↦ a.obj)) :=
  Quotient.liftOn₂ b a (fun b a ↦ Quotient.mk _ (Info.comp b a))
    (fun _ _ _ _ hb ha ↦ Quotient.sound (object_congruence ha hb))

/-- The hom-set identification respects the descended composition. -/
theorem objectQuotient_comp (b : Quotient (kerOf (fun a : Info J K ↦ a.obj)))
    (a : Quotient (kerOf (fun a : Info I J ↦ a.obj))) :
    objectQuotient I K (objectComp b a) =
      compose (objectQuotient J K b) (objectQuotient I J a) :=
  Quotient.inductionOn₂ b a forget_comp

/-- Concept-context infomorphism induced by a scale measure. -/
def onConcept (f : Arrow I J) : Hom I.concept J.concept :=
  Hom.map (toCompanion (complete f))

/-- The normalized pair is independent of the companion and gives the left square. -/
theorem onConcept_forget (a : Info I J) :
    onConcept (forget a) = Hom.map (toCompanion a) := by
  refine Hom.ext rfl ?_
  apply funext
  intro t
  apply Subtype.ext
  change I.d (companion I J a.obj t.val) = I.d (a.attr t.val)
  rw [companion_eq_normalization a.law, I.d_closure.idem]

/-- The two exact component formulas in the proposition on concept infomorphisms. -/
theorem concept_components (f : Arrow I J) :
    (onConcept f).obj = conceptLeft J f.val I ∧
      ∀ t : J.Intent, ((onConcept f).attr t).val = I.F (residual f.val (J.G t.val)) :=
  ⟨rfl, fun _ ↦ I.FGF _⟩

/-- The normalized incidence law holds on the ambient carriers as well. -/
theorem ambient_incidence (f : Arrow I J) :
    IsInfomorphism I J (fun a ↦ J.c (f.val a)) (companion I J f.val) :=
  fun a t ↦ ((complete f).law a t).trans (J.close_left _ _).symm

/-- Both components preserve the identity after restriction. -/
theorem onConcept_id (I : Context X U) : onConcept (one I) = Hom.id I.concept :=
  (onConcept_forget (Info.id I)).trans (Hom.map_id I)

/-- Composition on the right of the pair runs in reverse order. -/
theorem onConcept_comp (g : Arrow J K) (f : Arrow I J) :
    onConcept (compose g f) = Hom.comp (onConcept g) (onConcept f) :=
  (onConcept_forget (Info.comp (complete g) (complete f))).trans
    (Hom.map_comp (toCompanion (complete f)) (toCompanion (complete g)))

/-- The normalized object component is a scale measure. -/
def restrictScale (f : Arrow I J) : Arrow I.concept J.concept :=
  forget (fromCompanion (onConcept f))

/-- The normalized restriction of any concept-context arrow lifts along P. -/
theorem onConcept_full (a : Hom I.concept J.concept) : ∃ f : Arrow I J, onConcept f = a :=
  ⟨forget (fromCompanion (Hom.lift a)),
    (onConcept_forget _).trans (Hom.map_lift a)⟩

/-- Fullness of normalized scale restriction, with the ambient formula. -/
theorem restrictScale_full (g : Arrow I.concept J.concept) :
    ∃ f : Arrow I J, restrictScale f = g ∧ ∀ a, f.val a = (g.val (I.closeExtent a)).val := by
  let h := toCompanion (complete g)
  let a := fromCompanion (Hom.lift h)
  refine ⟨forget a, ?_, fun _ ↦ rfl⟩
  exact congrArg (fun b ↦ forget (fromCompanion b))
    ((onConcept_forget a).trans (Hom.map_lift h))

/-- Right adjoint on closed carriers, evaluated by the original join residual. -/
def right (f : Arrow I J) (b : J.Extent) : I.Extent :=
  ⟨residual f.val b.val, (f.property b.val b.property).1⟩

/-- The extent adjunction for every closed source and closed target argument. -/
theorem extent_adjunction (f : Arrow I J) :
    Adjunction (restrictScale f).val (right f) :=
  fun a b ↦ (J.c_closure.le_closed_iff b.property).trans
    ((f.property b.val b.property).2 a.val)

/-- Preservation in the extent lattices, including empty joins and meets. -/
theorem extent_properties (f : Arrow I J) :
    monotone (restrictScale f).val ∧ monotone (right f) ∧
    PreservesJoins (restrictScale f).val ∧
    ∀ S, right f (inf S) = inf (image (right f) S) :=
  let h := extent_adjunction f
  ⟨(adjunction_mono h).1, (adjunction_mono h).2,
    adjunction_preservesJoins h, adjunction_preservesMeets h⟩

/-- Forward transport in pair coordinates. -/
def forward (f : Arrow I J) (a : I.Concept) : J.Concept :=
  J.toConcept ((restrictScale f).val (I.toExtent a))

/-- Backward transport in pair coordinates. -/
def backward (f : Arrow I J) (b : J.Concept) : I.Concept :=
  I.toConcept (right f (J.toExtent b))

/-- Both coordinate formulas and the intent of the backward map. -/
theorem pair_formulas (f : Arrow I J) (a : I.Concept) (b : J.Concept) :
    (forward f a).extent = J.c (f.val a.extent) ∧
    (forward f a).intent = J.F (f.val a.extent) ∧
    (backward f b).extent = residual f.val b.extent ∧
    (backward f b).intent = I.F (residual f.val b.extent) ∧
    (backward f b).intent = companion I J f.val b.intent := by
  refine ⟨rfl, J.FGF _, rfl, rfl, ?_⟩
  unfold companion
  rw [b.extent_eq]
  rfl

/-- Adjunction in the concept-pair order. -/
theorem pair_adjunction (f : Arrow I J) (a : I.Concept) (b : J.Concept) :
    (forward f a).extent ⊑ b.extent ↔ a.extent ⊑ (backward f b).extent :=
  extent_adjunction f (I.toExtent a) (J.toExtent b)

/-- Q on scale measures. -/
def toBond (f : Arrow I J) : Bond I J := (complete f).induced

/-- The observable row at each object. -/
theorem toBond_incidence (f : Arrow I J) (a : X) (t : V) :
    (toBond f).rel.incidence a t ↔ J.incidence (f.val a) t :=
  (complete f).induced_incidence a t

/-- The generators are precisely the two displayed formulas. -/
theorem toBond_generators (f : Arrow I J) :
    (toBond f).rel.F = J.F ∘ f.val ∧ (toBond f).rel.G = residual f.val ∘ J.G :=
  ⟨funext (complete f).induced_F,
    funext (fun t ↦ ((complete f).induced_G t).trans (residual_G (complete f).law t).symm)⟩

/-- Q composed with U is the induced-bond functor. -/
theorem toBond_forget (a : Info I J) : toBond (forget a) = a.induced :=
  (Revision.induced_iff_closed_object _ a).mpr rfl

/-- Preservation of identities by Q. -/
theorem toBond_one (I : Context X U) : toBond (one I) = Bond.id I :=
  (toBond_forget (Info.id I)).trans (Info.induced_id I)

/-- Preservation of ordinary composition by Q. -/
theorem toBond_comp (g : Arrow J K) (f : Arrow I J) :
    toBond (compose g f) = Bond.comp (toBond g) (toBond f) :=
  (toBond_forget (Info.comp (complete g) (complete f))).trans (Info.induced_comp _ _)

/-- Every bond has a scale representative. -/
theorem toBond_full (R : Bond I J) : toBond (forget R.representative) = R :=
  (toBond_forget R.representative).trans R.induced_representative

/-- On identities this representative is the extent closure. -/
theorem representative_id (I : Context X U) :
    (forget (Bond.id I).representative).val = I.c := rfl

/-- Equality of induced bonds is equality of closed values on all inputs. -/
theorem toBond_kernel (f g : Arrow I J) :
    toBond f = toBond g ↔ J.c ∘ f.val = J.c ∘ g.val :=
  Revision.induced_iff_closed_object (complete f) (complete g)

/-- Restriction to source extents detects exactly the same equivalence. -/
theorem restrict_kernel (f g : Arrow I J) :
    J.c ∘ f.val = J.c ∘ g.val ↔ restrictScale f = restrictScale g := by
  constructor
  · intro h
    exact Subtype.ext (funext (fun a ↦ Subtype.ext (congrFun h a.val)))
  · intro h
    apply funext
    intro x
    exact (normalized_invariant (complete f).law x).symm.trans
      ((congrArg (fun k : Arrow I.concept J.concept ↦ (k.val (I.closeExtent x)).val) h).trans
        (normalized_invariant (complete g).law x))

/-- The closed-value relation is compatible with composition. -/
theorem closed_congruence {f f' : Arrow I J} {g g' : Arrow J K}
    (hf : J.c ∘ f.val = J.c ∘ f'.val) (hg : K.c ∘ g.val = K.c ∘ g'.val) :
    K.c ∘ (compose g f).val = K.c ∘ (compose g' f').val := by
  apply (toBond_kernel _ _).mp
  rw [toBond_comp, toBond_comp, (toBond_kernel _ _).mpr hf, (toBond_kernel _ _).mpr hg]

/-- The quotient hom-set uses equality of closed values, before restriction. -/
abbrev ClosedHom (I : Context X U) (J : Context Y V) :=
  Quotient (kerOf (fun f : Arrow I J ↦ J.c ∘ f.val))

/-- Explicit inverse on the quotient hom-set. -/
def closedQuotient (I : Context X U) (J : Context Y V) : ClosedHom I J ≃ Bond I J where
  toFun := Quotient.lift toBond (fun _ _ h ↦ (toBond_kernel _ _).mpr h)
  invFun := fun R ↦ Quotient.mk _ (forget R.representative)
  left_inv q := Quotient.inductionOn q (fun f ↦ Quotient.sound
    ((toBond_kernel _ f).mp (toBond_full (toBond f))))
  right_inv := toBond_full

/-- The exact identity class maps to the incidence bond. -/
theorem closedQuotient_id (I : Context X U) :
    closedQuotient I I (Quotient.mk _ (one I)) = Bond.id I := toBond_one I

/-- Composition on the closed-value quotient. -/
def closedComp (b : ClosedHom J K) (a : ClosedHom I J) : ClosedHom I K :=
  Quotient.liftOn₂ b a (fun g f ↦ Quotient.mk _ (compose g f))
    (fun _ _ _ _ hg hf ↦ Quotient.sound (closed_congruence hf hg))

/-- The quotient hom-set identification preserves composition. -/
theorem closedQuotient_comp (b : ClosedHom J K) (a : ClosedHom I J) :
    closedQuotient I K (closedComp b a) =
      Bond.comp (closedQuotient J K b) (closedQuotient I J a) :=
  Quotient.inductionOn₂ b a toBond_comp

/-- U on concept contexts has an inverse on every hom-set. -/
def forgetEquiv (I : Context X U) (J : Context Y V) (hi : ∀ t, I.d t = t) :
    Info I J ≃ Arrow I J where
  toFun := forget
  invFun := complete
  left_inv a := Info.ext rfl (funext (fun t ↦ (companion_eq_normalization a.law t).trans (hi _)))
  right_inv := forget_complete

/-- Q on concept contexts has an inverse on every hom-set. -/
def bondEquiv (I : Context X U) (J : Context Y V) (hj : ∀ y, J.c y = y) :
    Arrow I J ≃ Bond I J where
  toFun := toBond
  invFun := fun R ↦ forget R.representative
  left_inv f := by
    have h := (toBond_kernel _ _).mp (toBond_full (toBond f))
    exact Subtype.ext (funext (fun x ↦ (hj _).symm.trans ((congrFun h x).trans (hj _))))
  right_inv := toBond_full

/-- E on closed contexts uses all and only arbitrary-join-preserving functions. -/
theorem closed_iff_joins (hi : ∀ a, I.c a = a) (hj : ∀ b, J.c b = b) (f : X → Y) :
    Scale I J f ↔ PreservesJoins f := by
  constructor
  · intro hf
    exact adjunction_preservesJoins (h := residual f) (fun a b ↦ (hf b (hj b)).2 a)
  · exact fun hp b _ ↦ ⟨hi _, fun a ↦ preservesJoins_adjunction hp a b⟩

/-- Restrict a bond using its canonical scale representative. -/
def restrictBond (R : Bond I J) : Bond I.concept J.concept :=
  toBond (restrictScale (forget R.representative))

/-- The construction is literally intersection with the closed carriers. -/
theorem restrictBond_incidence (R : Bond I J) (a : I.Extent) (t : J.Intent) :
    (restrictBond R).rel.incidence a t ↔ R.rel.incidence a.val t.val := by
  unfold restrictBond
  rw [toBond_incidence, J.concept_incidence_iff]
  change J.incidence (J.c (R.representative.obj a.val)) t.val ↔ _
  rw [J.close_left, ← Info.induced_incidence R.representative, R.induced_representative]

/-- Lower right square. -/
theorem restrictBond_square (f : Arrow I J) :
    restrictBond (toBond f) = toBond (restrictScale f) :=
  congrArg toBond ((restrict_kernel _ _).mp ((toBond_kernel _ _).mp (toBond_full (toBond f))))

/-- Bond restriction is injective since the original incidence can be recovered. -/
theorem restrictBond_injective : Function.Injective (restrictBond (I := I) (J := J)) := by
  intro R S h
  apply Bond.ext
  intro a t
  rw [← R.absorb_left, ← S.absorb_left, ← R.absorb_right, ← S.absorb_right]
  exact (restrictBond_incidence R (I.closeExtent a) (J.closeIntent t)).symm.trans
    ((show (restrictBond R).rel.incidence (I.closeExtent a) (J.closeIntent t) ↔
        (restrictBond S).rel.incidence (I.closeExtent a) (J.closeIntent t) by rw [h]).trans
      (restrictBond_incidence S _ _))

/-- Fullness follows by lifting the object component and then using the square. -/
theorem restrictBond_full (R : Bond I.concept J.concept) :
    ∃ S : Bond I J, restrictBond S = R := by
  obtain ⟨f, hf, _⟩ := restrictScale_full (forget R.representative)
  exact ⟨toBond f, (restrictBond_square f).trans ((congrArg toBond hf).trans (toBond_full R))⟩

/-- Identity bond after restriction. -/
theorem restrictBond_id (I : Context X U) : restrictBond (Bond.id I) = Bond.id I.concept :=
  Bond.ext (fun a t ↦ (restrictBond_incidence _ a t).trans (I.concept_incidence_iff a t).symm)

/-- Bond restriction is compatible with composition. -/
theorem restrictBond_comp (Q : Bond J K) (R : Bond I J) :
    restrictBond (Bond.comp Q R) = Bond.comp (restrictBond Q) (restrictBond R) := by
  unfold restrictBond
  rw [Bond.representative_comp, forget_comp, ← toBond_comp]
  apply congrArg toBond
  exact congrArg (fun m ↦ forget (fromCompanion m)) (onConcept_comp _ _)

namespace Bundled
open CategoryTheory

/-- The same objects as the bond category, with exact arrows. -/
structure ExactContext where
  original : LatticeContext.{u}

instance : Category ExactContext.{u} where
  Hom C D := Arrow C.original.context D.original.context
  id C := one C.original.context
  comp f g := compose g f
  id_comp _ := Subtype.ext rfl
  comp_id _ := Subtype.ext rfl
  assoc _ _ _ := Subtype.ext rfl

/-- U. -/
def dropAttr : FunctionalContext.{u} ⥤ ExactContext.{u} where
  obj C := ⟨C.original⟩
  map := forget
  map_id C := forget_id C.original.context
  map_comp a b := forget_comp b a

instance : dropAttr.{u}.Full where
  map_surjective f := ⟨complete f, forget_complete f⟩

/-- Q. -/
def induced : ExactContext.{u} ⥤ LatticeContext.{u} where
  obj C := C.original
  map := toBond
  map_id C := toBond_one C.original.context
  map_comp f g := toBond_comp g f

instance : induced.{u}.Full where
  map_surjective R := ⟨forget R.representative, toBond_full R⟩

/-- The two quotient steps recover the induced bond. -/
theorem composite : dropAttr.{u} ⋙ induced = inducedBond :=
  Functor.hext (fun _ ↦ rfl) (fun _ _ a ↦ heq_of_eq (toBond_forget a))

/-- The full subcategory on concept contexts. -/
def exactClosed : ObjectProperty ExactContext.{u} :=
  fun C ↦ closedBondProperty C.original

/-- Closed object and attribute carriers with exact maps. -/
abbrev ClosedContext := exactClosed.{u}.FullSubcategory

/-- U restricted to concept contexts. -/
def dropClosed : ConceptContext.{u} ⥤ ClosedContext.{u} where
  obj C := ⟨⟨C.obj.original⟩, C.property⟩
  map a := ObjectProperty.homMk (forget a.hom)
  map_id _ := exactClosed.hom_ext rfl
  map_comp _ _ := exactClosed.hom_ext rfl

/-- Completion becomes functorial on concept contexts. -/
def addClosed : ClosedContext.{u} ⥤ ConceptContext.{u} where
  obj C := ⟨⟨C.obj.original⟩, C.property⟩
  map f := ObjectProperty.homMk (complete f.hom)
  map_id C := by
    apply ObjectProperty.hom_ext
    apply (forgetEquiv _ _ C.property.2).injective
    rfl
  map_comp {C D E} f g := by
    apply ObjectProperty.hom_ext
    apply (forgetEquiv _ _ C.property.2).injective
    rfl

/-- First strict inverse identity for the concept-context isomorphism. -/
theorem drop_add : dropClosed.{u} ⋙ addClosed = 𝟭 ConceptContext := by
  refine Functor.hext (fun C ↦ by cases C with | mk C h => cases C; rfl) ?_
  intro C D a
  apply heq_of_eq
  exact conceptClosed.hom_ext ((forgetEquiv _ _ C.property.2).symm_apply_apply a.hom)

/-- Second strict inverse identity. -/
theorem add_drop : addClosed.{u} ⋙ dropClosed = 𝟭 ClosedContext := by
  refine Functor.hext (fun C ↦ by cases C with | mk C h => cases C; rfl) ?_
  intro C D f
  apply heq_of_eq
  exact exactClosed.hom_ext (forget_complete f.hom)

/-- Comparison with Sup through the inverse of U on the closed contexts. -/
def extentEquivalence : ClosedContext.{u} ≌ Revision.SupObject.{u} :=
  (CategoryTheory.Equivalence.mk addClosed dropClosed
    (eqToIso add_drop.symm) (eqToIso drop_add)).trans conceptSupEquivalence

/-- This equivalence has the stated action on arrows. -/
theorem extentEquivalence_map {C D : ClosedContext.{u}} (f : C ⟶ D) :
    (extentEquivalence.functor.map f).val = f.hom.val := rfl

/-- Q restricted to concept contexts. -/
def inducedClosed : ClosedContext.{u} ⥤ ConceptBondContext.{u} :=
  addClosed ⋙ conceptInfoToBond

/-- Inverse taking the canonical representative on concept contexts. -/
def fromClosedBond : ConceptBondContext.{u} ⥤ ClosedContext.{u} :=
  conceptBondToInfo ⋙ dropClosed

/-- The representative recovers the original map on closed carriers. -/
theorem induced_from : inducedClosed.{u} ⋙ fromClosedBond = 𝟭 ClosedContext := by
  refine Functor.hext (fun C ↦ by cases C with | mk C h => cases C; rfl) ?_
  intro C D f
  apply heq_of_eq
  exact exactClosed.hom_ext ((bondEquiv _ _ D.property.1).symm_apply_apply f.hom)

/-- The induced bond of the recovered map is the original bond. -/
theorem from_induced : fromClosedBond.{u} ⋙ inducedClosed = 𝟭 ConceptBondContext := by
  refine Functor.hext (fun C ↦ by cases C; rfl) ?_
  intro C D R
  exact heq_of_eq (closedBondProperty.hom_ext (toBond_full R.hom))

/-- The bond comparison is an equivalence. -/
def restrictionEquivalence : LatticeContext.{u} ≌ ConceptBondContext.{u} :=
  bondConceptEquivalence.trans (CategoryTheory.Equivalence.mk conceptInfoToBond conceptBondToInfo
    (eqToIso concept_bond_info_strict_inverse.symm) (eqToIso concept_info_bond_strict_inverse))

/-- Its map is the actual incidence restriction. -/
theorem restriction_map {C D : LatticeContext.{u}} (R : C ⟶ D) :
    (restrictionEquivalence.functor.map R).hom = restrictBond R := by
  change (fromCompanion (Hom.map (toCompanion R.representative))).induced = _
  rw [← onConcept_forget, ← toBond_forget]
  rfl

/-- P on exact arrows. -/
def projectScale : ExactContext.{u} ⥤ ClosedContext.{u} where
  obj C := ⟨⟨ofContext C.original.context.concept⟩,
    C.original.context.concept_c, C.original.context.concept_d⟩
  map f := ObjectProperty.homMk (restrictScale f)
  map_id C := exactClosed.hom_ext (congrArg (fun m ↦ forget (fromCompanion m))
    (onConcept_id C.original.context))
  map_comp f g := exactClosed.hom_ext (congrArg (fun m ↦ forget (fromCompanion m))
    (onConcept_comp g f))

instance : projectScale.{u}.Full where
  map_surjective a := by
    obtain ⟨f, hf, _⟩ := restrictScale_full a.hom
    exact ⟨f, exactClosed.hom_ext hf⟩

/-- P on infomorphisms. -/
def projectInfo : FunctionalContext.{u} ⥤ ConceptContext.{u} where
  obj C := ⟨⟨ofContext C.original.context.concept⟩,
    C.original.context.concept_c, C.original.context.concept_d⟩
  map a := ObjectProperty.homMk (fromCompanion (Hom.map (toCompanion a)))
  map_id C := conceptClosed.hom_ext (congrArg fromCompanion (Hom.map_id C.original.context))
  map_comp a b := conceptClosed.hom_ext (congrArg fromCompanion
    (Hom.map_comp (toCompanion a) (toCompanion b)))

instance : projectInfo.{u}.Full where
  map_surjective a := ⟨fromCompanion (Hom.lift (toCompanion a.hom)),
    conceptClosed.hom_ext (congrArg fromCompanion (Hom.map_lift (toCompanion a.hom)))⟩

/-- Commutativity of the lower left square. -/
theorem info_square : projectInfo.{u} ⋙ dropClosed = dropAttr ⋙ projectScale :=
  Functor.hext (fun _ ↦ rfl) (fun _ _ _ ↦ heq_of_eq (exactClosed.hom_ext rfl))

/-- Commutativity of the lower right square. -/
theorem bond_square :
    induced.{u} ⋙ restrictionEquivalence.functor = projectScale ⋙ inducedClosed := by
  refine Functor.hext (fun _ ↦ rfl) ?_
  intro C D f
  apply heq_of_eq
  apply ObjectProperty.hom_ext
  exact (restriction_map (induced.map f)).trans (restrictBond_square f)

/-- On concept contexts the subtype carriers are canonically isomorphic to the originals. -/
def infoSection : conceptInfoInclusion.{u} ⋙ projectInfo ≅ 𝟭 ConceptContext := conceptCounit

/-- Evaluation and closure give the corresponding section up to natural isomorphism. -/
def scaleSection : exactClosed.{u}.ι ⋙ projectScale ≅ 𝟭 ClosedContext :=
  NatIso.ofComponents (fun C ↦ exactClosed.isoMk {
    hom := forget (fromCompanion (Hom.sectionMap C.obj.original.context))
    inv := forget (fromCompanion (Hom.retract C.obj.original.context))
    hom_inv_id := Subtype.ext (funext C.obj.original.context.closeExtent_closed)
    inv_hom_id := Subtype.ext (funext C.property.1) }) (by
      intro C D f
      apply ObjectProperty.hom_ext
      exact Subtype.ext (funext (fun a ↦ D.property.1 (f.hom.val a.val))))

/-- The total two-element context. The order on propositions is implication. -/
def total : Context Prop Prop := totalContext

/-- Its only extent is the top. -/
theorem total_c (p : Prop) : total.c p = True :=
  propext ⟨fun _ ↦ trivial, fun _ ↦ ((total.incidence_iff_le_G True _).mp trivial) trivial⟩

/-- Intent closure is also constant at the top. -/
theorem total_d (p : Prop) : total.d p = True :=
  propext ⟨fun _ ↦ trivial, fun _ ↦
    ((total.incidence_iff_le_F _ True).mp trivial) trivial⟩

/-- The nonidentity companion with constant top value. -/
def constantAttr : Info total total := ⟨id, fun _ ↦ True, fun _ _ ↦ Iff.rfl⟩

/-- The object reversal with identity companion. -/
def reversal : Info total total := ⟨Not, id, fun _ _ ↦ Iff.rfl⟩

/-- U cannot distinguish the two companions. -/
theorem drop_not_faithful : ¬dropAttr.{0}.Faithful := by
  intro h
  have he : constantAttr = Info.id total :=
    h.map_injective (X := ⟨ofContext total⟩) (Y := ⟨ofContext total⟩)
      (a₁ := constantAttr) (a₂ := Info.id total) rfl
  exact (congrArg (fun m : Info total total ↦ m.attr False) he).mp trivial

/-- The reversal differs from the identity at the lower endpoint. -/
theorem reversal_ne : forget reversal ≠ one total := by
  intro h
  exact (congrArg (fun f : Arrow total total ↦ f.val False) h).mp (fun a ↦ a)

/-- The reversal and identity induce the same bond. -/
theorem same_bond : toBond (forget reversal) = toBond (one total) :=
  (toBond_kernel _ _).mpr (funext (fun x ↦ (total_c (¬ x)).trans (total_c x).symm))

/-- Q loses the distinction on exact values. -/
theorem induced_not_faithful : ¬induced.{0}.Faithful := by
  intro h
  exact reversal_ne (h.map_injective (X := ⟨ofContext total⟩) (Y := ⟨ofContext total⟩)
    (a₁ := forget reversal) (a₂ := one total) same_bond)

/-- P on exact functions loses the same distinction. -/
theorem projectScale_not_faithful : ¬projectScale.{0}.Faithful := by
  intro h
  have he := (restrict_kernel _ _).mp ((toBond_kernel _ _).mp same_bond)
  exact reversal_ne (h.map_injective (X := ⟨ofContext total⟩) (Y := ⟨ofContext total⟩)
    (a₁ := forget reversal) (a₂ := one total) (exactClosed.hom_ext he))

/-- P on pairs likewise loses the distinction, even with a common companion. -/
theorem projectInfo_not_faithful : ¬projectInfo.{0}.Faithful := by
  intro h
  have he : Hom.map (toCompanion reversal) = Hom.map (toCompanion (Info.id total)) :=
    (Hom.equivalent_iff_map_eq _ _).mp ((kernel_iff _ _).mp
      ((toBond_forget reversal).symm.trans (same_bond.trans (toBond_forget (Info.id total)))))
  have hi : reversal = Info.id total :=
    h.map_injective (X := ⟨ofContext total⟩) (Y := ⟨ofContext total⟩)
      (a₁ := reversal) (a₂ := Info.id total) (conceptClosed.hom_ext (congrArg fromCompanion he))
  exact reversal_ne (congrArg forget hi)

/-- The two canonical sections of the quotient maps fail to preserve identities. -/
theorem identity_obstructions :
    complete (one total) ≠ Info.id total ∧
    forget (Bond.id total).representative ≠ one total := by
  constructor
  · intro h
    have e := congrArg Info.attr h
    rw [complete_one] at e
    exact ((total_d False).symm.trans (congrFun e False)).mp trivial
  · intro h
    have e := congrArg Subtype.val h
    rw [representative_id] at e
    exact ((total_c False).symm.trans (congrFun e False)).mp trivial

/-- Closure inserted at the intermediate stage breaks the two identity laws. -/
theorem inserted_closure :
    (∀ a, reversal.obj (total.c a) = False) ∧
      reversal.obj ∘ total.c ≠ reversal.obj ∧ total.c ∘ reversal.obj ≠ reversal.obj := by
  refine ⟨fun a ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [total_c]
    exact propext ⟨fun h ↦ h trivial, False.elim⟩
  · have k : ¬ total.c False := (congrFun h False).mpr (fun a ↦ a)
    exact k ((total_c False).mpr trivial)
  · have k : ¬ True := (congrFun h True).mp ((total_c _).mpr trivial)
    exact k trivial

end Bundled

namespace Examples
open Bundled Lean.Order.CompleteLattice

/-- Each proposition is one of the two endpoints, with the order given by implication. -/
theorem two_values (p : Prop) : p = False ∨ p = True := by
  by_cases hp : p
  · exact Or.inr (propext ⟨fun _ ↦ trivial, fun _ ↦ hp⟩)
  · exact Or.inl (propext ⟨hp, False.elim⟩)

/-- The total context has constant derivations. -/
theorem total_derivations (p : Prop) : total.F p = True ∧ total.G p = True :=
  ⟨propext ⟨fun _ ↦ trivial, fun _ ↦
    ((total.incidence_iff_le_F p True).mp trivial) trivial⟩,
   propext ⟨fun _ ↦ trivial, fun _ ↦
    ((total.incidence_iff_le_G True p).mp trivial) trivial⟩⟩

/-- The second context in the closed-source counterexample. -/
def axes : Context Prop Prop :=
  Context.ofGalois Not Not (fun _ _ ↦ ⟨fun h a t ↦ h t a, fun h t a ↦ h a t⟩)

/-- Incidence is exactly membership in the row or column through zero. -/
theorem axes_incidence (p q : Prop) : axes.incidence p q ↔ p = False ∨ q = False := by
  change (p → ¬q) ↔ _
  rcases two_values p with rfl | rfl <;> rcases two_values q with rfl | rfl <;> simp

/-- Both derivations reverse the chain. -/
theorem axes_derivations (p : Prop) : axes.F p = ¬p ∧ axes.G p = ¬p :=
  ⟨Context.ofGalois_F .., Context.ofGalois_G ..⟩

/-- Every element is closed in the second context. -/
theorem axes_c (p : Prop) : axes.c p = p := by
  unfold Context.c
  rw [(axes_derivations p).1, (axes_derivations _).2]
  exact propext Classical.not_not

/-- The reversal takes top to bottom, so every residual is top. -/
theorem residual_reversal (q : Prop) : residual Not q = True :=
  propext ⟨fun _ ↦ trivial, fun _ ↦
    (le_residual (f := Not) (a := True) (b := q) (fun h ↦ (h trivial).elim)) trivial⟩

/-- The weakened test keeps residual closedness but quantifies only over source extents. -/
def Weak (I J : Context Prop Prop) (f : Prop → Prop) : Prop :=
  ∀ b, J.c b = b → I.c (residual f b) = residual f b ∧
    ∀ a, I.c a = a → (f a ⊑ b ↔ a ⊑ residual f b)

/-- The reversal from the total context passes the closed-source tests. -/
theorem weak_reversal : Weak total axes Not := by
  intro b _
  rw [residual_reversal]
  refine ⟨total_c _, fun a ha ↦ ?_⟩
  rw [← (total_c a).symm.trans ha]
  exact ⟨fun _ ↦ id, fun _ h ↦ (h trivial).elim⟩

/-- The exact obstruction occurs at source and target bottom. -/
theorem failed_test : (False ⊑ residual Not False) ∧ ¬(Not False ⊑ False) :=
  ⟨False.elim, fun h ↦ h id⟩

/-- No scale measure and no companion survive the full source quantifier. -/
theorem no_companion :
    ¬Scale total axes Not ∧ ¬∃ g, IsInfomorphism total axes Not g := by
  have h : ¬Scale total axes Not := fun s ↦ failed_test.2
    (((s False (axes_c False)).2 False).mpr failed_test.1)
  exact ⟨h, fun e ↦ h ((scale_iff_info ..).mpr e)⟩

/-- Precomposing by the opposite identity map breaks even the weakened test. -/
theorem weak_composition :
    Scale axes total id ∧ Weak axes total id ∧ Weak total axes Not ∧
      ¬Weak axes axes (Not ∘ id) := by
  have h := (identity_test axes total).1.mpr (fun _ _ ↦ axes_c _)
  refine ⟨h, fun b hb ↦ ⟨(h b hb).1, fun a _ ↦ (h b hb).2 a⟩, weak_reversal, ?_⟩
  exact fun e ↦ failed_test.2 (((e False (axes_c False)).2 False (axes_c False)).mpr
    failed_test.1)

/-- On the total context the same reversal is an exact scale measure with identity companion. -/
theorem nonmonotone :
    Scale total total Not ∧ IsInfomorphism total total Not id ∧
      ¬monotone Not ∧ ¬PreservesJoins Not ∧ ¬Adjunction Not (residual Not) := by
  have h : ¬monotone Not := fun m ↦ m False True False.elim id trivial
  exact ⟨(forget reversal).property, reversal.law, h, fun p ↦ h (preservesJoins_mono p),
    fun r ↦ failed_test.2 ((r False False).mpr failed_test.1)⟩

/-- Reversal fails at the empty join itself. -/
theorem empty_join_fails :
    Not (Sup (fun _ : Prop ↦ False)) ≠ Sup (image Not (fun _ ↦ False)) := by
  have h : Sup (fun _ : Prop ↦ False) ⊑ False := sup_le _ (fun _ h ↦ h.elim)
  have k : Sup (image Not (fun _ ↦ False)) ⊑ False := sup_le _ (fun _ ⟨_, h, _⟩ ↦ h.elim)
  exact fun e ↦ k (e.mp h)

/-- The sole extent is sent to a nonextent by the exact map. -/
theorem restriction_fails :
    total.c True = True ∧ total.c (Not True) ≠ Not True ∧ total.c (Not True) = True :=
  ⟨total_c _, fun e ↦ e.mp ((total_c _).mpr trivial) trivial, total_c _⟩

end Examples

section Identity
variable (D : Context X V)

/-- The two maps for the identity on a common lattice are closure and inclusion. -/
theorem identity_extent (h : Scale I D id) :
    (∀ a : I.Extent, ((restrictScale ⟨id, h⟩).val a).val = D.c a.val) ∧
    (∀ b : D.Extent, (right ⟨id, h⟩ b).val = b.val) ∧
    (complete ⟨id, h⟩).attr = I.F ∘ D.G :=
  ⟨fun _ ↦ rfl, fun _ ↦ residual_id _,
    funext (fun t ↦ congrArg I.F (residual_id (D.G t)))⟩

/-- Mutual inverses on extents detect equality of the two closure operators. -/
theorem reconstruction (h : Scale I D id) :
    let f : Arrow I D := ⟨id, h⟩
    (Function.LeftInverse (right f) (restrictScale f).val ∧
      Function.RightInverse (right f) (restrictScale f).val) ↔ I.c = D.c := by
  let f : Arrow I D := ⟨id, h⟩
  have e : ∀ b, (right f b).val = b.val := (identity_extent D h).2.1
  constructor
  · rintro ⟨hl, _⟩
    have fix (a : I.Extent) : D.c a.val = a.val :=
      (e _).symm.trans (congrArg Subtype.val (hl a))
    funext x
    apply rel_antisymm (((identity_test I D).2.mp h) x)
    exact (D.c_closure.le_closed_iff (fix (I.closeExtent x))).mpr (I.le_c x)
  · intro eq
    constructor
    · intro a
      apply Subtype.ext
      exact (e _).trans ((congrFun eq a.val).symm.trans a.property)
    · intro b
      apply Subtype.ext
      exact (congrArg D.c (e b)).trans b.property

end Identity

end ScaleChecks.Comparison
end
