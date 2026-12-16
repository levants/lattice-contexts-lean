module
public import LimitsChecks.WideProducts
public import LimitsChecks.ProductPreservation

/-! # One-sided preservation by the induced-bond functor, Section 15.1 -/
@[expose] public section
noncomputable section
universe u
namespace LimitsChecks.Boundary
open CharacterizationsChecks BondChecks BondChecks.Categorical CategoryTheory CategoryTheory.Limits
open LimitsChecks.Categorical

/-- Restrict the induced-bond functor to a wide intermediate category. -/
def inducedOn {D : ClassOf.{u}} (d : Intermediate D) : Wide d ⥤ LatticeContext.{u} where
  obj X := X.ctx.original
  map f := f.val.induced
  map_id X := Info.induced_id X.ctx.original.context
  map_comp f g := Info.induced_comp g.val f.val

variable {T : Type u}

/-- The coordinate fan with only the attribute join law imposed. -/
def attrFan (K : T → Wide greatestDual.{u}.1) : Fan K :=
  Fan.mk ⟨⟨productObject (fun i ↦ (K i).ctx.original)⟩⟩ (fun i ↦
    ⟨functionalProjection (fun j ↦ (K j).ctx.original.context) i,
      (functional_projection_joins _ i).2⟩)

/-- Arbitrary cones in the attribute category, including those with nonmonotone object maps. -/
def attrFanLimit (K : T → Wide greatestDual.{u}.1) : IsLimit (attrFan K) := by
  refine Fan.IsLimit.mk _ (fun s ↦ ⟨combinedInfo s.pt.ctx.original.context
    (fun i ↦ (K i).ctx.original.context) (fun i ↦ (s.proj i).val),
    combinedMap_joins (fun i ↦ (s.proj i).val.attr) (fun i ↦ (s.proj i).property)⟩) ?_ ?_
  · exact fun s i ↦ Subtype.ext (functional_factorization _ _
      (fun j ↦ (s.proj j).val) (fun j ↦ (s.proj j).property) i)
  · exact fun s m hm ↦ Subtype.ext (functional_unique _ _ (fun i ↦ (s.proj i).val)
      m.val m.property (fun i ↦ congrArg Subtype.val (hm i)))

/-- The coordinate cofan with only the object join law imposed. -/
def objCofan (K : T → Wide intermediateObj.{u}) : Cofan K :=
  Cofan.mk ⟨⟨productObject (fun i ↦ (K i).ctx.original)⟩⟩ (fun i ↦
    ⟨functionalCoprojection (fun j ↦ (K j).ctx.original.context) i,
      (functional_coprojection_joins _ i).1⟩)

/-- All object-side mediators are admissible and unique. -/
def objCofanColimit (K : T → Wide intermediateObj.{u}) : IsColimit (objCofan K) := by
  refine Cofan.IsColimit.mk _ (fun s ↦ ⟨combinedCoInfo (fun i ↦ (K i).ctx.original.context)
    s.pt.ctx.original.context (fun i ↦ (s.inj i).val),
    combinedMap_joins (fun i ↦ (s.inj i).val.obj) (fun i ↦ (s.inj i).property)⟩) ?_ ?_
  · exact fun s i ↦ Subtype.ext (functional_coproduct_factorization _ _
      (fun j ↦ (s.inj j).val) (fun j ↦ (s.inj j).property) i)
  · exact fun s m hm ↦ Subtype.ext (functional_coproduct_unique _ _ (fun i ↦ (s.inj i).val)
      m.val m.property (fun i ↦ congrArg Subtype.val (hm i)))

/-- The transition to bonds preserves every attribute-side product. -/
theorem preserveAttr (K : T → Wide greatestDual.{u}.1) :
    PreservesLimit (Discrete.functor K) (inducedOn greatestDual.1) := by
  apply preservesLimit_of_preserves_limit_cone (attrFanLimit K)
  refine (isLimitMapConeFanMkEquiv (inducedOn greatestDual.1) K _).symm ?_
  change IsLimit (Fan.mk (productObject (fun i ↦ (K i).ctx.original))
    (fun t ↦ (functionalProjection (fun i ↦ (K i).ctx.original.context) t).induced) :
      Fan (fun i ↦ (K i).ctx.original))
  simp only [projection_induced]
  exact productIsLimit (fun i ↦ (K i).ctx.original)

/-- The transition to bonds preserves every object-side coproduct. -/
theorem preserveObj (K : T → Wide intermediateObj.{u}) :
    PreservesColimit (Discrete.functor K) (inducedOn intermediateObj) := by
  apply preservesColimit_of_preserves_colimit_cocone (objCofanColimit K)
  refine (isColimitMapCoconeCofanMkEquiv (inducedOn intermediateObj) K _).symm ?_
  change IsColimit (Cofan.mk (productObject (fun i ↦ (K i).ctx.original))
    (fun t ↦ (functionalCoprojection (fun i ↦ (K i).ctx.original.context) t).induced) :
      Cofan (fun i ↦ (K i).ctx.original))
  simp only [coprojection_induced]
  exact Cofan.IsColimit.mk _ (fun s ↦ coproductBond (fun i ↦ (K i).ctx.original.context)
    s.pt.context s.inj) (fun s i ↦ coproduct_factorization _ _ s.inj i)
    (fun s m hm ↦ coproduct_unique _ _ s.inj m hm)

end LimitsChecks.Boundary
end
