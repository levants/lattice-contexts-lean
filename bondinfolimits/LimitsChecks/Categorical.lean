module

public import LimitsChecks.Regression
public import BondChecksRevision
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Opposites

/-!
# Bundled completeness and cocompleteness

These instances use the paper's direct product and restricted-context equalizer, rather
than assuming completeness as an input. All diagrams are small relative to universe `u`.
-/

@[expose] public section
universe u
namespace LimitsChecks.Categorical
open CharacterizationsChecks BondChecks BondChecks.Categorical CategoryTheory
open CategoryTheory.Limits

noncomputable def productObject {T : Type u} (K : T → LatticeContext.{u}) : LatticeContext.{u} :=
  ofContext (coordinate (fun t ↦ (K t).context))

noncomputable def productFan {T : Type u} (K : T → LatticeContext.{u}) : Fan K :=
  Fan.mk (productObject K) (projectionBond (fun t ↦ (K t).context))

noncomputable def productIsLimit {T : Type u} (K : T → LatticeContext.{u}) :
    IsLimit (productFan K) :=
  Fan.IsLimit.mk _ (fun s ↦ productBond s.pt.context (fun t ↦ (K t).context) s.proj)
    (fun s t ↦ product_factorization s.pt.context (fun t ↦ (K t).context) s.proj t)
    (fun s m hm ↦ product_unique s.pt.context (fun t ↦ (K t).context) s.proj m hm)

noncomputable instance bondProducts : HasProducts.{u} LatticeContext.{u} :=
  hasProducts_of_limit_fans productFan productIsLimit

noncomputable def equalizerFork {K L : LatticeContext.{u}} (R Q : K ⟶ L) : Fork R Q :=
  Fork.ofι (f := R) (g := Q)
    (P := ofContext (restricted K.context (equalizerCarrier R Q)))
    (inclusion K.context (equalizerCarrier R Q)) (equalizer_equalizes R Q)

noncomputable def equalizerIsLimit {K L : LatticeContext.{u}} (R Q : K ⟶ L) :
    IsLimit (equalizerFork R Q) :=
  Fork.IsLimit.mk _ (fun s ↦ equalizerLift R Q s.ι s.condition)
    (fun s ↦ equalizer_factorization R Q s.ι s.condition)
    (fun s m hm ↦ inclusion_cancel K.context _ m _
      (hm.trans (equalizer_factorization R Q s.ι s.condition).symm))

noncomputable instance bondHasEqualizer {K L : LatticeContext.{u}} (R Q : K ⟶ L) :
    HasEqualizer R Q := ⟨⟨equalizerFork R Q, equalizerIsLimit R Q⟩⟩

noncomputable instance bondEqualizers : HasEqualizers LatticeContext.{u} :=
  hasEqualizers_of_hasLimit_parallelPair LatticeContext

/-- The direct constructions now yield all small limits as a Mathlib instance. -/
noncomputable instance bondComplete : HasLimitsOfSize.{u, u} LatticeContext.{u} :=
  has_limits_of_hasEqualizers_and_products

/-- Self-duality transports limits in the opposite category to colimits here. -/
noncomputable instance bondCocomplete : HasColimitsOfSize.{u, u} LatticeContext.{u} :=
  Adjunction.has_colimits_of_equivalence bondSelfDuality.inverse

noncomputable instance quotientComplete : HasLimitsOfSize.{u, u} QuotientContext.{u} :=
  Adjunction.has_limits_of_equivalence quotientBondEquivalence.functor

noncomputable instance quotientCocomplete : HasColimitsOfSize.{u, u} QuotientContext.{u} :=
  Adjunction.has_colimits_of_equivalence quotientBondEquivalence.functor

/-- The previously cited equivalence is a fully bundled categorical equivalence. -/
noncomputable def supEquivalence : LatticeContext.{u} ≌ BondChecks.Revision.SupObject.{u} :=
  bondSupEquivalence

/-- Its morphism map is exactly the closed-extent map used in the paper. -/
theorem supEquivalence_map {K L : LatticeContext.{u}} (R : K ⟶ L) (a : K.context.Extent) :
    ((supEquivalence.functor.map R).val a).val = L.context.G (R.rel.F a.val) := by
  exact bondConcept_object_component R a

end LimitsChecks.Categorical
