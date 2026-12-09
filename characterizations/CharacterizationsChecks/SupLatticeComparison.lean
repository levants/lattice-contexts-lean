module

public import CharacterizationsChecks.MathlibCategory

/-! # Concept contexts and the category of complete lattices with arbitrary-join maps -/

@[expose] public section

namespace CharacterizationsChecks.MathlibCategory

open CategoryTheory Lean.Order Lean.Order.PartialOrder
open scoped Std.Internal.Order

universe u

/-- A complete lattice in the same order convention as both carriers of an LTContext. -/
structure SupLattice where
  carrier : Type u
  lattice : Lean.Order.CompleteLattice carrier

attribute [instance] SupLattice.lattice

/-- Composition preserves arbitrary joins because the right adjoints compose in reverse order. -/
theorem comp_preserves_joins {L M N : SupLattice} {f : L.carrier → M.carrier}
    {g : M.carrier → N.carrier} (hf : PreservesJoins f) (hg : PreservesJoins g) :
    PreservesJoins (g ∘ f) :=
  adjunction_preservesJoins (h := residual f ∘ residual g) fun a c ↦
    (preservesJoins_adjunction hg (f a) c).trans (preservesJoins_adjunction hf a _)

instance : Category SupLattice.{u} where
  Hom L M := {f : L.carrier → M.carrier // PreservesJoins f}
  id L := ⟨id, adjunction_preservesJoins (h := @id L.carrier) fun _ _ ↦ Iff.rfl⟩
  comp f g := ⟨g.val ∘ f.val, comp_preserves_joins f.property g.property⟩

/-- The conjugate of the attribute component is the order-theoretic right adjoint. -/
theorem concept_object_adjunction {C D : ConceptContext.{u}} (a : C ⟶ D) :
    Adjunction a.hom.obj (C.obj.context.G ∘ a.hom.attr ∘ D.obj.context.F) := by
  intro x y
  have h := (isInfomorphism_iff_le _ _ _ _).mp a.hom.law x (D.obj.context.F y)
  change (x ⊑ _) ↔ a.hom.obj x ⊑ D.obj.context.c y at h
  rw [D.property.1] at h
  exact h.symm

/-- Forget the attribute component and retain the object complete lattice and its left adjoint. -/
def supLatticeFunctor : ConceptContext.{u} ⥤ SupLattice.{u} where
  obj C := ⟨C.obj.objects, C.obj.objectLattice⟩
  map a := ⟨a.hom.obj, adjunction_preservesJoins (concept_object_adjunction a)⟩

instance : supLatticeFunctor.{u}.Faithful where
  map_injective {C D} a b he := by
    have hobj : a.hom.obj = b.hom.obj := congrArg Subtype.val he
    apply ObjectProperty.hom_ext
    apply Hom.ext hobj
    have ha : IsInfomorphism C.obj.context D.obj.context b.hom.obj a.hom.attr :=
      hobj ▸ a.hom.law
    funext t
    have ht := (companions_iff_same_normalization b.hom.law a.hom.attr).mp ha t
    simpa only [C.property.2] using ht

instance : supLatticeFunctor.{u}.Full where
  map_surjective {C D} f := by
    have hf : ∀ x, f.val (C.obj.context.c x) ⊑ D.obj.context.c (f.val x) := by
      intro x
      rw [C.property.1]
      exact D.obj.context.le_c _
    exact ⟨ObjectProperty.homMk
      ⟨f.val, companion C.obj.context D.obj.context f.val, (join_completion f.property hf).1⟩,
      Subtype.ext rfl⟩

/-- Realize each complete lattice with all its elements as objects and its dual as attributes. -/
noncomputable def orderConcept (L : SupLattice.{u}) : ConceptContext.{u} := by
  let I : Context L.carrier (Dual L.carrier) :=
    Context.ofGalois Dual.mk Dual.val (fun _ _ ↦ Iff.rfl)
  have hf (x : L.carrier) : I.F x = Dual.mk x :=
    Context.ofGalois_F (X := L.carrier) (U := Dual L.carrier) _ _ _ x
  have hg (t : Dual L.carrier) : I.G t = t.val :=
    Context.ofGalois_G (X := L.carrier) (U := Dual L.carrier) _ _ _ t
  refine ⟨ofContext I, ?_, ?_⟩
  · exact fun x ↦ (congrArg I.G (hf x)).trans (hg _)
  · exact fun t ↦ (congrArg I.F (hg t)).trans (hf _)

theorem supLatticeFunctor_surjective : Function.Surjective supLatticeFunctor.{u}.obj :=
  fun L ↦ ⟨orderConcept L, rfl⟩

instance : supLatticeFunctor.{u}.EssSurj :=
  supLatticeFunctor.essSurj_of_surj supLatticeFunctor_surjective

instance : supLatticeFunctor.{u}.IsEquivalence where

/-- The equivalence at the end of Section 4.2, with its unit and counit isomorphisms. -/
noncomputable def supLatticeEquivalence : ConceptContext.{u} ≌ SupLattice.{u} :=
  supLatticeFunctor.asEquivalence

end CharacterizationsChecks.MathlibCategory
