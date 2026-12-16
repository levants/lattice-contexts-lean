module

public import LimitsChecks.FunctionalEqualizers
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Equalizers

/-! # Transpose duality for join-preserving infomorphisms -/

@[expose] public section
universe u
namespace LimitsChecks.Categorical
open CharacterizationsChecks BondChecks BondChecks.Categorical CategoryTheory CategoryTheory.Limits

/-- Transposition interchanges the two join-preserving components. -/
def joinTranspose : JoinContext.{u}ᵒᵖ ⥤ JoinContext.{u} where
  obj C := ⟨transposeObject C.unop.original⟩
  map a := ⟨a.unop.hom.transpose, a.unop.attr_joins, a.unop.obj_joins⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Both successive transposes recover the original context and morphism. -/
def joinSelfDuality : JoinContext.{u}ᵒᵖ ≌ JoinContext.{u} where
  functor := joinTranspose
  inverse := joinTranspose.rightOp
  unitIso := NatIso.ofComponents (fun C ↦ Iso.refl C) (by
    intro C D a
    exact congrArg (fun f : D.unop ⟶ C.unop ↦ f.op) (JoinArrow.ext (Info.ext rfl rfl)))
  counitIso := NatIso.ofComponents (fun C ↦ Iso.refl C) (by
    intro C D a
    exact JoinArrow.ext (Info.ext rfl rfl))
  functor_unitIso_comp _ := JoinArrow.ext (Info.ext rfl rfl)

/-- Transpose the small limits constructed from functional products and equalizers. -/
noncomputable instance joinCocomplete : HasColimitsOfSize.{u, u} JoinContext.{u} :=
  Adjunction.has_colimits_of_equivalence joinSelfDuality.inverse

variable {K L : JoinContext.{u}} (f h : K ⟶ L)

/-- The transpose equalizer gives the object quotient, attribute inclusion, and cofork. -/
noncomputable def joinCoequalizerCofork : Cofork f h :=
  let f' := joinTranspose.map f.op
  let h' := joinTranspose.map h.op
  let e := joinEqualizerFork f' h'
  Cofork.ofπ (joinSelfDuality.functor.map e.ι.op) (by
    exact congrArg (fun k ↦ joinSelfDuality.functor.map (Quiver.Hom.op k)) e.condition)

/-- The explicit cofork is colimiting by transpose duality. -/
noncomputable def joinCoequalizerIsColimit : IsColimit (joinCoequalizerCofork f h) := by
  let f' := joinTranspose.map f.op
  let h' := joinTranspose.map h.op
  let e := joinEqualizerFork f' h'
  have w : f'.op ≫ e.ι.op = h'.op ≫ e.ι.op := congrArg Quiver.Hom.op e.condition
  have hc := Fork.isLimitOfιEquivIsColimitOp e.ι e.ι e.condition w rfl
    (joinEqualizerIsLimit f' h')
  exact isColimitCoforkMapOfIsColimit joinSelfDuality.functor w hc
end LimitsChecks.Categorical
