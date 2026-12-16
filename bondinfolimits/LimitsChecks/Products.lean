module

public import LimitsChecks.Order

/-!
# Coordinate contexts and direct bond products

The product and synchronized relations are constructed from the incidence axioms.
The final theorem includes existence and uniqueness for arbitrary, possibly empty, families.
-/

@[expose] public section
universe u v w x y
namespace LimitsChecks
open CharacterizationsChecks BondChecks Lean.Order Lean.Order.PartialOrder
open Lean.Order.CompleteLattice

variable {T : Type u} {X : T → Type v} {U : T → Type w}
variable [∀ t, CompleteLattice (X t)] [∀ t, CompleteLattice (U t)]

/-- The actual coordinatewise incidence, with arbitrary-join-closed fibers. -/
def coordinate (I : ∀ t, Context (X t) (U t)) : Context (∀ t, X t) (∀ t, U t) where
  incidence a b := ∀ t, (I t).incidence (a t) (b t)
  lower_left h hb t := (I t).lower_left (h t) (hb t)
  lower_right h ha t := (I t).lower_right (h t) (ha t)
  join_left S b h t := by
    rw [sup_apply]
    exact (I t).join_left _ (b t) (fun _ ⟨a, ha, he⟩ ↦ he ▸ h a ha t)
  join_right a S h t := by
    rw [sup_apply]
    exact (I t).join_right (a t) _ (fun _ ⟨b, hb, he⟩ ↦ he ▸ h b hb t)

theorem coordinate_F (I : ∀ t, Context (X t) (U t)) (a : ∀ t, X t) :
    (coordinate I).F a = fun t ↦ (I t).F (a t) := by
  apply rel_antisymm
  · have h := ((coordinate I).incidence_iff_le_F a ((coordinate I).F a)).mpr rel_refl
    exact fun t ↦ ((I t).incidence_iff_le_F _ _).mp (h t)
  · apply ((coordinate I).incidence_iff_le_F _ _).mp
    exact fun t ↦ ((I t).incidence_iff_le_F _ _).mpr rel_refl

theorem coordinate_G (I : ∀ t, Context (X t) (U t)) (b : ∀ t, U t) :
    (coordinate I).G b = fun t ↦ (I t).G (b t) := by
  apply rel_antisymm
  · have h := ((coordinate I).incidence_iff_le_G ((coordinate I).G b) b).mpr rel_refl
    exact fun t ↦ ((I t).incidence_iff_le_G _ _).mp (h t)
  · apply ((coordinate I).incidence_iff_le_G _ _).mp
    exact fun t ↦ ((I t).incidence_iff_le_G _ _).mpr rel_refl

theorem coordinate_c (I : ∀ t, Context (X t) (U t)) (a : ∀ t, X t) :
    (coordinate I).c a = fun t ↦ (I t).c (a t) := by
  unfold Context.c
  rw [coordinate_F, coordinate_G]

theorem coordinate_d (I : ∀ t, Context (X t) (U t)) (b : ∀ t, U t) :
    (coordinate I).d b = fun t ↦ (I t).d (b t) := by
  unfold Context.d
  rw [coordinate_G, coordinate_F]

variable {A : Type x} [CompleteLattice A]

/-- Common-source synchronization is a Galois ideal before any bond hypotheses. -/
def synchronized (R : ∀ t, Context A (U t)) : Context A (∀ t, U t) where
  incidence a b := ∀ t, (R t).incidence a (b t)
  lower_left h hb t := (R t).lower_left h (hb t)
  lower_right h ha t := (R t).lower_right (h t) (ha t)
  join_left S b h t := (R t).join_left S (b t) (fun a ha ↦ h a ha t)
  join_right a S h t := by
    rw [sup_apply]
    exact (R t).join_right a _ (fun _ ⟨b, hb, he⟩ ↦ he ▸ h b hb t)

theorem synchronized_F (R : ∀ t, Context A (U t)) (a : A) :
    (synchronized R).F a = fun t ↦ (R t).F a := by
  apply rel_antisymm
  · have h := ((synchronized R).incidence_iff_le_F a ((synchronized R).F a)).mpr rel_refl
    exact fun t ↦ ((R t).incidence_iff_le_F _ _).mp (h t)
  · apply ((synchronized R).incidence_iff_le_F _ _).mp
    exact fun t ↦ ((R t).incidence_iff_le_F _ _).mpr rel_refl

theorem synchronized_G (R : ∀ t, Context A (U t)) (b : ∀ t, U t) :
    (synchronized R).G b = iInf (fun t ↦ (R t).G (b t)) := by
  apply rel_antisymm
  · apply le_iInf
    intro t
    apply ((R t).incidence_iff_le_G _ _).mp
    exact (((synchronized R).incidence_iff_le_G _ _).mpr rel_refl) t
  · apply ((synchronized R).incidence_iff_le_G _ _).mp
    exact fun t ↦ ((R t).incidence_iff_le_G _ _).mpr (iInf_le _ t)

variable {B : Type y} [CompleteLattice B]

/-- The synchronized cone is an actual bond, with closed rows and columns derived. -/
noncomputable def productBond (I : Context A B) (J : ∀ t, Context (X t) (U t))
    (R : ∀ t, Bond I (J t)) : Bond I (coordinate J) where
  rel := synchronized (fun t ↦ (R t).rel)
  row_closed a := by
    rw [synchronized_F, coordinate_d]
    exact funext (fun t ↦ (R t).row_closed a)
  col_closed b := by
    rw [synchronized_G]
    exact closed_iInf I.c_closure _ (fun t ↦ (R t).col_closed (b t))

/-- Projection relation; no choice of off-coordinate values is required. -/
def projectionRelation (I : ∀ t, Context (X t) (U t)) (t : T) :
    Context (∀ s, X s) (U t) where
  incidence a b := (I t).incidence (a t) b
  lower_left h hb := (I t).lower_left (h t) hb
  lower_right := (I t).lower_right
  join_left S b h := by
    rw [sup_apply]
    exact (I t).join_left _ b (fun _ ⟨a, ha, he⟩ ↦ he ▸ h a ha)
  join_right a S h := (I t).join_right (a t) S h

theorem projection_F (I : ∀ t, Context (X t) (U t)) (t : T) (a : ∀ s, X s) :
    (projectionRelation I t).F a = (I t).F (a t) := rfl

noncomputable def projectionBond (I : ∀ t, Context (X t) (U t)) (t : T) :
    Bond (coordinate I) (I t) where
  rel := projectionRelation I t
  row_closed a := (I t).FGF (a t)
  col_closed b := by
    apply rel_antisymm
    · apply ((projectionRelation I t).incidence_iff_le_G _ _).mp
      change (I t).incidence (((coordinate I).c ((projectionRelation I t).G b)) t) b
      rw [coordinate_c]
      apply ((I t).close_left _ _).mpr
      exact ((projectionRelation I t).incidence_iff_le_G _ _).mpr rel_refl
    · exact (coordinate I).le_c _

theorem product_factorization (I : Context A B) (J : ∀ t, Context (X t) (U t))
    (R : ∀ t, Bond I (J t)) (t : T) :
    Bond.comp (projectionBond J t) (productBond I J R) = R t := by
  apply Bond.ext
  intro a b
  rw [Bond.comp_incidence]
  change (J t).incidence (((coordinate J).G ((productBond I J R).rel.F a)) t) b ↔
    (R t).rel.incidence a b
  rw [coordinate_G, show (productBond I J R).rel.F a = fun s ↦ (R s).rel.F a from
    synchronized_F _ a]
  rw [(J t).incidence_iff_le_F]
  change b ⊑ (J t).d ((R t).rel.F a) ↔ (R t).rel.incidence a b
  rw [(R t).row_closed, (R t).rel.incidence_iff_le_F]

theorem product_unique (I : Context A B) (J : ∀ t, Context (X t) (U t))
    (R : ∀ t, Bond I (J t)) (Q : Bond I (coordinate J))
    (h : ∀ t, Bond.comp (projectionBond J t) Q = R t) : Q = productBond I J R := by
  have hF (a : A) : Q.rel.F a = fun t ↦ (R t).rel.F a := by
    apply funext
    intro t
    have he := congrArg (fun P ↦ P.rel.F a) (h t)
    rw [Bond.comp_F] at he
    change (J t).F (((coordinate J).G (Q.rel.F a)) t) = (R t).rel.F a at he
    rw [coordinate_G] at he
    have hc := congrArg (fun b ↦ b t) (Q.row_closed a)
    rw [coordinate_d] at hc
    exact hc.symm.trans he
  apply Bond.ext
  intro a b
  rw [Q.rel.incidence_iff_le_F, (productBond I J R).rel.incidence_iff_le_F, hF]
  rw [show (productBond I J R).rel.F a = fun t ↦ (R t).rel.F a from synchronized_F _ a]

/-- Full direct product universal property, including the empty-index terminal case. -/
theorem bond_product (I : Context A B) (J : ∀ t, Context (X t) (U t))
    (R : ∀ t, Bond I (J t)) :
    ∃ P : Bond I (coordinate J), (∀ t, Bond.comp (projectionBond J t) P = R t) ∧
      ∀ Q, (∀ t, Bond.comp (projectionBond J t) Q = R t) → Q = P :=
  ⟨productBond I J R, product_factorization I J R, product_unique I J R⟩

end LimitsChecks
