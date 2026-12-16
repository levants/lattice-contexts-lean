module

public import LimitsChecks.Categorical
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-! # Concept pairs and the zero object in the join-preserving functional category -/

@[expose] public section
universe u
namespace LimitsChecks.Categorical
open CharacterizationsChecks BondChecks BondChecks.Categorical CategoryTheory
open CategoryTheory.Limits Lean.Order Lean.Order.PartialOrder Lean.Order.CompleteLattice

/-- The explicit concept-pair representation of the canonical context. -/
noncomputable def canonicalConceptEquiv (L : Type u) [Lean.Order.CompleteLattice L] :
    (canonical L).Concept ≃ L where
  toFun a := a.extent
  invFun a := ⟨a, Dual.mk a, canonical_G _, canonical_F _⟩
  left_inv a := by
    cases a with
    | mk a t hg hf =>
      have ht := (canonical_F a).symm.trans hf
      cases ht.symm
      rfl
  right_inv _ := rfl

/-- The equivalence preserves and reflects the concept order, read on extents. -/
theorem canonicalConcept_order (L : Type u) [Lean.Order.CompleteLattice L]
    (a b : (canonical L).Concept) :
    a.extent ⊑ b.extent ↔ canonicalConceptEquiv L a ⊑ canonicalConceptEquiv L b := Iff.rfl

instance canonicalConceptPartialOrder (L : Type u) [Lean.Order.CompleteLattice L] :
    Lean.Order.PartialOrder (canonical L).Concept where
  rel a b := a.extent ⊑ b.extent
  rel_refl := rel_refl
  rel_trans := rel_trans
  rel_antisymm h k := (canonicalConceptEquiv L).injective (rel_antisymm h k)

noncomputable instance canonicalConceptLattice (L : Type u) [Lean.Order.CompleteLattice L] :
    Lean.Order.CompleteLattice (canonical L).Concept where
  toPartialOrder := canonicalConceptPartialOrder L
  has_sup S := by
    let e := canonicalConceptEquiv L
    refine ⟨e.symm (Sup (image e S)), ?_⟩
    intro b
    change Sup (image e S) ⊑ b.extent ↔ _
    constructor
    · intro h a ha
      change a.extent ⊑ b.extent
      exact rel_trans (Lean.Order.le_sup _ ⟨a, ha, rfl⟩) h
    · intro h
      exact Lean.Order.sup_le _ (fun _ ⟨a, ha, he⟩ ↦ he ▸ h a ha)

/-- The order equivalence carries all concept joins to joins of the original lattice. -/
theorem canonicalConcept_joins (L : Type u) [Lean.Order.CompleteLattice L] :
    PreservesJoins (canonicalConceptEquiv L) := by
  intro S
  apply rel_antisymm
  · have h : Sup S ⊑ (canonicalConceptEquiv L).symm
        (Sup (image (canonicalConceptEquiv L) S)) := by
      apply Lean.Order.sup_le
      intro a ha
      exact Lean.Order.le_sup _ ⟨a, ha, rfl⟩
    exact h
  · apply Lean.Order.sup_le
    intro _ ⟨a, ha, he⟩
    exact he ▸ Lean.Order.le_sup S ha

structure JoinContext where
  original : LatticeContext.{u}

structure JoinArrow (C D : JoinContext.{u}) where
  hom : Info C.original.context D.original.context
  obj_joins : PreservesJoins hom.obj
  attr_joins : PreservesJoins hom.attr

theorem JoinArrow.ext {C D : JoinContext.{u}} {a b : JoinArrow C D} (h : a.hom = b.hom) :
    a = b := by
  cases a
  cases b
  cases h
  rfl

instance : Category JoinContext.{u} where
  Hom := JoinArrow
  id C := ⟨Info.id C.original.context, Revision.preservesJoins_id, Revision.preservesJoins_id⟩
  comp a b := ⟨Info.comp b.hom a.hom,
    Revision.preservesJoins_comp (f := a.hom.obj) (g := b.hom.obj) a.obj_joins b.obj_joins,
    Revision.preservesJoins_comp (f := b.hom.attr) (g := a.hom.attr) b.attr_joins a.attr_joins⟩
  id_comp _ := JoinArrow.ext (Info.ext rfl rfl)
  comp_id _ := JoinArrow.ext (Info.ext rfl rfl)
  assoc _ _ _ := JoinArrow.ext (Info.ext rfl rfl)

noncomputable def joinProductObject {T : Type u} (K : T → JoinContext.{u}) : JoinContext.{u} :=
  ⟨productObject (fun t ↦ (K t).original)⟩

noncomputable def joinProductFan {T : Type u} (K : T → JoinContext.{u}) : Fan K :=
  Fan.mk (joinProductObject K) (fun t ↦ ⟨functionalProjection (fun t ↦ (K t).original.context) t,
    (functional_projection_joins _ t).1, (functional_projection_joins _ t).2⟩)

noncomputable def joinProductIsLimit {T : Type u} (K : T → JoinContext.{u}) :
    IsLimit (joinProductFan K) := by
  refine Fan.IsLimit.mk _ (fun s ↦ ⟨combinedInfo s.pt.original.context
    (fun t ↦ (K t).original.context) (fun t ↦ (s.proj t).hom),
    (combinedInfo_joins _ _ _ (fun t ↦ (s.proj t).obj_joins)
      (fun t ↦ (s.proj t).attr_joins)).1,
    (combinedInfo_joins _ _ _ (fun t ↦ (s.proj t).obj_joins)
      (fun t ↦ (s.proj t).attr_joins)).2⟩) ?_ ?_
  · intro s t
    apply JoinArrow.ext
    exact functional_factorization _ _ _ (fun t ↦ (s.proj t).attr_joins) t
  · intro s m hm
    apply JoinArrow.ext
    exact functional_unique _ _ _ m.hom m.attr_joins (fun t ↦ congrArg JoinArrow.hom (hm t))

noncomputable instance joinProducts : HasProducts.{u} JoinContext.{u} :=
  hasProducts_of_limit_fans joinProductFan joinProductIsLimit

noncomputable def joinCoproductCofan {T : Type u} (K : T → JoinContext.{u}) : Cofan K :=
  Cofan.mk (joinProductObject K) (fun t ↦ ⟨functionalCoprojection
    (fun t ↦ (K t).original.context) t, (functional_coprojection_joins _ t).1,
    (functional_coprojection_joins _ t).2⟩)

noncomputable def joinCoproductIsColimit {T : Type u} (K : T → JoinContext.{u}) :
    IsColimit (joinCoproductCofan K) := by
  refine Cofan.IsColimit.mk _ (fun s ↦ ⟨combinedCoInfo (fun t ↦ (K t).original.context)
    s.pt.original.context (fun t ↦ (s.inj t).hom), ?_, ?_⟩) ?_ ?_
  · exact (combinedInfo_joins _ _ (fun t ↦ (s.inj t).hom.transpose)
      (fun t ↦ (s.inj t).attr_joins) (fun t ↦ (s.inj t).obj_joins)).2
  · exact (combinedInfo_joins _ _ (fun t ↦ (s.inj t).hom.transpose)
      (fun t ↦ (s.inj t).attr_joins) (fun t ↦ (s.inj t).obj_joins)).1
  · intro s t
    apply JoinArrow.ext
    exact functional_coproduct_factorization _ _ _ (fun t ↦ (s.inj t).obj_joins) t
  · intro s m hm
    apply JoinArrow.ext
    exact functional_coproduct_unique _ _ _ m.hom m.obj_joins
      (fun t ↦ congrArg JoinArrow.hom (hm t))

noncomputable instance joinCoproducts : HasCoproducts.{u} JoinContext.{u} :=
  hasCoproducts_of_colimit_cofans joinCoproductCofan joinCoproductIsColimit

instance onePointLattice : Lean.Order.CompleteLattice PUnit.{u + 1} where
  rel _ _ := True
  rel_refl := trivial
  rel_trans _ _ := trivial
  rel_antisymm _ _ := Subsingleton.elim _ _
  has_sup _ := ⟨PUnit.unit, fun _ ↦ ⟨fun _ _ _ ↦ trivial, fun _ ↦ trivial⟩⟩

def zeroContext : Context PUnit.{u + 1} PUnit.{u + 1} where
  incidence _ _ := True
  lower_left _ _ := trivial
  lower_right _ _ := trivial
  join_left _ _ _ := trivial
  join_right _ _ _ := trivial

abbrev zeroObject : JoinContext.{u} :=
  ⟨⟨PUnit, PUnit, onePointLattice, onePointLattice, zeroContext⟩⟩

theorem bottomMap_joins {A B : Type u} [Lean.Order.CompleteLattice A]
    [Lean.Order.CompleteLattice B] : PreservesJoins (fun _ : A ↦ (bottom : B)) := by
  intro S
  apply rel_antisymm (bottom_le _)
  apply Lean.Order.sup_le
  intro _ ⟨_, _, he⟩
  exact he ▸ rel_refl

noncomputable def toZero (C : JoinContext.{u}) : C ⟶ zeroObject where
  hom := ⟨fun _ ↦ PUnit.unit, fun _ ↦ bottom,
    fun a _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ C.original.context.join_right a
      (fun _ ↦ False) (fun _ h ↦ h.elim)⟩⟩
  obj_joins _ := Subsingleton.elim _ _
  attr_joins := bottomMap_joins

noncomputable def fromZero (C : JoinContext.{u}) : zeroObject ⟶ C where
  hom := ⟨fun _ ↦ bottom, fun _ ↦ PUnit.unit,
    fun _ t ↦ ⟨fun _ ↦ C.original.context.join_left (fun _ ↦ False) t
      (fun _ h ↦ h.elim), fun _ ↦ trivial⟩⟩
  obj_joins := bottomMap_joins
  attr_joins _ := Subsingleton.elim _ _

theorem toZero_unique (C : JoinContext.{u}) (a : C ⟶ zeroObject) : a = toZero C := by
  apply JoinArrow.ext
  apply Info.ext
  · exact funext (fun _ ↦ Subsingleton.elim _ _)
  · apply funext
    intro t
    have ht : t = (bottom : PUnit.{u + 1}) := Subsingleton.elim _ _
    change a.hom.attr t = bottom
    rw [ht, preserves_bottom a.attr_joins]

theorem fromZero_unique (C : JoinContext.{u}) (a : zeroObject ⟶ C) : a = fromZero C := by
  apply JoinArrow.ext
  apply Info.ext
  · apply funext
    intro t
    have ht : t = (bottom : PUnit.{u + 1}) := Subsingleton.elim _ _
    change a.hom.obj t = bottom
    rw [ht, preserves_bottom a.obj_joins]
  · exact funext (fun _ ↦ Subsingleton.elim _ _)

theorem zeroObject_isZero : IsZero zeroObject.{u} where
  unique_to C := ⟨⟨⟨fromZero C⟩, fromZero_unique C⟩⟩
  unique_from C := ⟨⟨⟨toZero C⟩, toZero_unique C⟩⟩

instance joinZero : HasZeroObject JoinContext.{u} := ⟨⟨zeroObject, zeroObject_isZero⟩⟩

end LimitsChecks.Categorical
