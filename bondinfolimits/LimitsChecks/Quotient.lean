module

public import LimitsChecks.Canonical

/-! # Products and equalizers on quotient hom-sets -/

@[expose] public section
universe u v w x y z
namespace LimitsChecks
open CharacterizationsChecks BondChecks Lean.Order Lean.Order.PartialOrder
open Lean.Order.CompleteLattice

variable {X : Type u} {U : Type v} {Y : Type w} {V : Type x}
variable [CompleteLattice X] [CompleteLattice U] [CompleteLattice Y] [CompleteLattice V]
variable {I : Context X U} {J : Context Y V}

theorem quotient_injective {a b : Info.QHom I J}
    (h : Info.quotientToBond a = Info.quotientToBond b) : a = b :=
  (Info.bond_quotient_roundtrip a).symm.trans
    ((congrArg Info.bondToQuotient h).trans (Info.bond_quotient_roundtrip b))

variable {T : Type z} {A : T → Type u} {B : T → Type v}
variable [∀ t, CompleteLattice (A t)] [∀ t, CompleteLattice (B t)]

theorem projection_induced (K : ∀ t, Context (A t) (B t)) (t : T) :
    (functionalProjection K t).induced = projectionBond K t := by
  apply Bond.ext
  intro a b
  exact Info.induced_incidence _ a b

theorem induced_transpose (a : Info I J) : a.transpose.induced = a.induced.transpose := by
  apply Bond.ext
  intro t x
  rw [Info.induced_incidence]
  change I.incidence x (a.attr t) ↔ a.induced.rel.incidence x t
  rw [a.induced_incidence]
  exact a.law x t

theorem coprojection_induced (K : ∀ t, Context (A t) (B t)) (t : T) :
    (functionalCoprojection K t).induced = coprojectionBond K t := by
  change (functionalProjection (fun s ↦ (K s).transpose) t).transpose.induced = _
  rw [induced_transpose, projection_induced]
  rfl

/-- The induced-bond construction preserves the explicit functional coproduct mediator. -/
theorem coproduct_induced (K : ∀ t, Context (A t) (B t)) (a : ∀ t, Info (K t) J) :
    (combinedCoInfo K J a).induced = coproductBond K J (fun t ↦ (a t).induced) := by
  change (combinedInfo J.transpose (fun t ↦ (K t).transpose)
    (fun t ↦ (a t).transpose)).transpose.induced = _
  rw [induced_transpose, product_induced]
  have h := funext (fun t ↦ induced_transpose (a t))
  rw [h]
  rfl

/-- The quotient product has the same representing object and actual projection classes. -/
theorem quotient_product (K : ∀ t, Context (A t) (B t)) (a : ∀ t, Info.QHom I (K t)) :
    ∃ P : Info.QHom I (coordinate K),
      (∀ t, Info.quotientComp (Info.bondToQuotient (projectionBond K t)) P = a t) ∧
      ∀ Q, (∀ t, Info.quotientComp (Info.bondToQuotient (projectionBond K t)) Q = a t) →
        Q = P := by
  let R := productBond I K (fun t ↦ Info.quotientToBond (a t))
  have hf (t : T) : Info.quotientComp (Info.bondToQuotient (projectionBond K t))
      (Info.bondToQuotient R) = a t := by
    apply quotient_injective
    rw [Info.quotientToBond_comp, Info.quotient_bond_roundtrip,
      Info.quotient_bond_roundtrip]
    exact product_factorization I K _ t
  refine ⟨Info.bondToQuotient R, hf, ?_⟩
  intro Q hQ
  apply quotient_injective
  rw [Info.quotient_bond_roundtrip]
  apply product_unique I K _ (Info.quotientToBond Q)
  intro t
  have h := congrArg Info.quotientToBond (hQ t)
  rw [Info.quotientToBond_comp, Info.quotient_bond_roundtrip] at h
  exact h

variable {Z : Type y} {W : Type z} [CompleteLattice Z] [CompleteLattice W]

/-- Unique equalizer factorization after passing to arbitrary functional-pair classes. -/
theorem quotient_equalizer (R Q : Bond I J) {L : Context Z W} (P : Info.QHom L I)
    (h : Info.quotientComp (Info.bondToQuotient R) P =
      Info.quotientComp (Info.bondToQuotient Q) P) :
    ∃ T : Info.QHom L (restricted I (equalizerCarrier R Q)),
      Info.quotientComp (Info.bondToQuotient (inclusion I (equalizerCarrier R Q))) T = P ∧
      ∀ S, Info.quotientComp (Info.bondToQuotient (inclusion I (equalizerCarrier R Q))) S = P →
        S = T := by
  have he := congrArg Info.quotientToBond h
  rw [Info.quotientToBond_comp, Info.quotientToBond_comp,
    Info.quotient_bond_roundtrip, Info.quotient_bond_roundtrip] at he
  let lift := equalizerLift R Q (Info.quotientToBond P) he
  have hf : Info.quotientComp (Info.bondToQuotient (inclusion I (equalizerCarrier R Q)))
      (Info.bondToQuotient lift) = P := by
    apply quotient_injective
    rw [Info.quotientToBond_comp, Info.quotient_bond_roundtrip,
      Info.quotient_bond_roundtrip]
    exact equalizer_factorization R Q _ he
  refine ⟨Info.bondToQuotient lift, hf, ?_⟩
  intro S hS
  apply quotient_injective
  rw [Info.quotient_bond_roundtrip]
  apply inclusion_cancel I _ (Info.quotientToBond S) lift
  have hs := congrArg Info.quotientToBond hS
  rw [Info.quotientToBond_comp, Info.quotient_bond_roundtrip] at hs
  exact hs.trans (equalizer_factorization R Q _ he).symm

end LimitsChecks
