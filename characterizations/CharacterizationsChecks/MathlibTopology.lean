module

public import CharacterizationsChecks.MathlibCategory
public import Mathlib.Topology.Continuous
public import Mathlib.Topology.Category.TopCat.Basic

/-!
# Topological spaces and their closed-set contexts

This interface uses Mathlib's `TopologicalSpace`, `Continuous`, `IsClosed` and `TopCat` directly.
In particular the continuity criterion is connected to the standard topological definition,
rather than imposed as a closure-space hypothesis.
-/

@[expose] public section

universe u v

namespace CharacterizationsChecks.MathlibTopology

open scoped Std.Internal.Order
open CategoryTheory

variable {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]

noncomputable def topologicalClosure (M : Type u) [TopologicalSpace M] :
    ClosureSpace (M → Prop) where
  c A x := x ∈ closure (Set.ofPred A)
  laws := {
    extensive := fun _ ↦ subset_closure
    mono := fun _ _ h ↦ closure_mono h
    idem := fun _ ↦ congrArg Set.Mem closure_closure }

theorem attribute_isClosed (A : (topologicalClosure M).Attrs) : IsClosed (Set.ofPred A.val.val) :=
  closure_eq_iff_isClosed.mp (congrArg Set.ofPred A.val.property)

noncomputable def closedAttributesEquiv :
    (topologicalClosure M).Attrs ≃ OrderDual {A : Set M // IsClosed A} where
  toFun A := ⟨Set.ofPred A.val.val, attribute_isClosed A⟩
  invFun A := ⟨⟨(· ∈ A.val), congrArg Set.Mem A.property.closure_eq⟩⟩
  left_inv _ := Dual.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

theorem closed_attributes_order (A B : (topologicalClosure M).Attrs) :
    Lean.Order.PartialOrder.rel A B ↔ closedAttributesEquiv A ≤ closedAttributesEquiv B :=
  Iff.rfl

theorem topological_continuity_iff (f : M → N) :
    Continuous f ↔ ∀ A, Lean.Order.PartialOrder.rel
      (image f ((topologicalClosure M).c A)) ((topologicalClosure N).c (image f A)) :=
  ⟨fun h A ↦ continuous_iff_image_closure_subset_closure_image.mp h (Set.ofPred A),
   fun h ↦ continuous_iff_image_closure_subset_closure_image.mpr fun A ↦ h (· ∈ A)⟩

noncomputable def topologicalHom (f : M → N) (hf : Continuous f) :
    Hom (topologicalClosure M).theta (topologicalClosure N).theta :=
  pointHom (topologicalClosure M) (topologicalClosure N) f
    ((topological_continuity_iff f).mp hf)

/-- The converse uses genuine topological continuity, not a separately defined predicate. -/
theorem completable_iff_continuous (f : M → N) :
    (∃ g, IsInfomorphism (topologicalClosure M).theta
      (topologicalClosure N).theta (image f) g) ↔
      Continuous f :=
  (point_completion_iff (topologicalClosure M) (topologicalClosure N) f).trans
    (topological_continuity_iff f).symm

theorem topologicalHom_obj (f : M → N) (hf : Continuous f) (A : Set M) :
    (topologicalHom f hf).obj (· ∈ A) = (· ∈ f '' A) := rfl

theorem topologicalHom_attr (f : M → N) (hf : Continuous f)
    (A : (topologicalClosure N).Attrs) :
    ((topologicalHom f hf).attr A).val.val = (· ∈ f ⁻¹' Set.ofPred A.val.val) := rfl

theorem topological_companion_unique (f : M → N) (hf : Continuous f)
    {g : (topologicalClosure N).Attrs → (topologicalClosure M).Attrs}
    (hg : IsInfomorphism (topologicalClosure M).theta (topologicalClosure N).theta (image f) g) :
    g = (topologicalHom f hf).attr :=
  ClosureSpace.theta_companion_unique _ _ hg (topologicalHom f hf).law

/-- The concept extent is the same closed subset as its intent, in standard topology. -/
theorem topological_concept_diagonal (A : (topologicalClosure M).theta.Concept) :
    A.extent = A.intent.val.val ∧ IsClosed (Set.ofPred A.extent) := by
  have h := (topologicalClosure M).theta_concept_diagonal A
  exact ⟨h.1, closure_eq_iff_isClosed.mp (congrArg Set.ofPred h.2)⟩

noncomputable def closedImage (f : M → N) (A : {A : Set M // IsClosed A}) :
    {B : Set N // IsClosed B} := ⟨closure (f '' A.val), isClosed_closure⟩

def closedPreimage (f : M → N) (hf : Continuous f) (B : {B : Set N // IsClosed B}) :
    {A : Set M // IsClosed A} := ⟨f ⁻¹' B.val, B.property.preimage hf⟩

/-- The Section 5.3 Galois connection on topological closed sets. -/
theorem closed_set_adjunction (f : M → N) (hf : Continuous f) :
    GaloisConnection (closedImage f) (closedPreimage f hf) := by
  intro A B
  change closure (f '' A.val) ⊆ B.val ↔ A.val ⊆ f ⁻¹' B.val
  constructor
  · intro h x hx
    exact h (subset_closure ⟨x, hx, rfl⟩)
  · intro h
    exact closure_minimal (Set.image_subset_iff.mpr h) B.property

/-- Section 5.3 as a bundled functor out of Mathlib's category of topological spaces. -/
noncomputable def topologicalFunctor : TopCat.{u} ⥤ MathlibCategory.LTContext.{u} where
  obj M := MathlibCategory.ofContext (topologicalClosure M).theta
  map f := topologicalHom (fun x ↦ f x) f.hom.continuous
  map_id M := pointHom_id (topologicalClosure M) _
  map_comp f h := pointHom_comp _ _ _ (fun x ↦ f x) (fun x ↦ h x) _ _ _

instance : topologicalFunctor.{u}.Faithful where
  map_injective := by
    intro M N f g h
    apply TopCat.ext
    exact congrFun (image_faithful (congrArg Hom.obj h))

/-- Example 5.9 also refutes fullness of the actual functor on `TopCat`. -/
theorem topologicalFunctor_not_full : ¬ topologicalFunctor.{0}.Full := by
  intro h
  let _ : TopologicalSpace Unit := ⊥
  let _ : TopologicalSpace Bool := ⊥
  let M : TopCat := TopCat.of Unit
  let N : TopCat := TopCat.of Bool
  let a : topologicalFunctor.obj M ⟶ topologicalFunctor.obj N := {
    obj := relationImage
    attr := fun B ↦
      ⟨⟨relationCompanion B.val.val, congrArg Set.Mem (isClosed_discrete _).closure_eq⟩⟩
    law := by
      intro A B
      constructor
      · intro h y hy
        exact h () hy y
      · intro h x hx y
        cases x
        exact h y hx }
  obtain ⟨f, hf⟩ := h.map_surjective a
  exact discrete_not_from_point_map ⟨(fun x ↦ f x), congrArg Hom.obj hf⟩

/-- The identity from discrete Bool to indiscrete Bool closes a singleton to the entire space. -/
theorem discrete_indiscrete_closed_image (b : Bool) :
    @Continuous Bool Bool ⊥ ⊤ id ∧
    @IsClosed Bool ⊥ ({b} : Set Bool) ∧
    @closure Bool ⊤ (id '' ({b} : Set Bool)) = Set.univ := by
  refine ⟨continuous_top, ?_, ?_⟩
  · let _ : TopologicalSpace Bool := ⊥
    exact isClosed_discrete _
  · let _ : TopologicalSpace Bool := ⊤
    exact closure_indiscrete ((Set.singleton_nonempty b).image id)

end CharacterizationsChecks.MathlibTopology
