module

public import LimitsChecks.ConceptsAndZero
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-! # Preservation of small products and coproducts by induced bonds -/

@[expose] public section
universe u
namespace LimitsChecks.Categorical
open CharacterizationsChecks BondChecks BondChecks.Categorical CategoryTheory CategoryTheory.Limits

/-- Restrict the induced-bond functor to join-preserving pairs. -/
noncomputable def joinInducedBond : JoinContext.{u} ⥤ LatticeContext.{u} where
  obj K := K.original
  map a := a.hom.induced
  map_id K := Info.induced_id K.original.context
  map_comp a b := Info.induced_comp b.hom a.hom

/-- The image of the functional product fan has the coordinate bond projections. -/
theorem inducedBond_preservesProduct {T : Type u} (K : T → JoinContext.{u}) :
    PreservesLimit (Discrete.functor K) joinInducedBond := by
  apply preservesLimit_of_preserves_limit_cone (joinProductIsLimit K)
  refine (isLimitMapConeFanMkEquiv joinInducedBond K _).symm ?_
  change IsLimit (Fan.mk (productObject (fun t ↦ (K t).original))
    (fun t ↦ (functionalProjection (fun i ↦ (K i).original.context) t).induced) :
      Fan (fun t ↦ (K t).original))
  simp only [projection_induced]
  exact productIsLimit (fun t ↦ (K t).original)

/-- The image of the functional coproduct cofan has the coordinate bond coprojections. -/
theorem inducedBond_preservesCoproduct {T : Type u} (K : T → JoinContext.{u}) :
    PreservesColimit (Discrete.functor K) joinInducedBond := by
  apply preservesColimit_of_preserves_colimit_cocone (joinCoproductIsColimit K)
  refine (isColimitMapCoconeCofanMkEquiv joinInducedBond K _).symm ?_
  change IsColimit (Cofan.mk (productObject (fun t ↦ (K t).original))
    (fun t ↦ (functionalCoprojection (fun i ↦ (K i).original.context) t).induced) :
      Cofan (fun t ↦ (K t).original))
  simp only [coprojection_induced]
  exact Cofan.IsColimit.mk _ (fun s ↦ coproductBond (fun t ↦ (K t).original.context)
    s.pt.context s.inj) (fun s t ↦ coproduct_factorization _ _ s.inj t)
    (fun s m hm ↦ coproduct_unique _ _ s.inj m hm)

end LimitsChecks.Categorical
