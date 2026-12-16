module

public import LimitsChecks.Products

/-!
# Direct restricted-context equalizers

The carrier assumes only closure under closed ambient joins, never ambient meets.
The mediating bond retains the incoming relation, exactly as in the manuscript.
-/

@[expose] public section
universe u v w x y z
namespace LimitsChecks
open CharacterizationsChecks BondChecks Lean.Order Lean.Order.PartialOrder
open Lean.Order.CompleteLattice

variable {X : Type u} {U : Type v} {Y : Type w} {V : Type x}
variable [CompleteLattice X] [CompleteLattice U] [CompleteLattice Y] [CompleteLattice V]

/-- An equalizer is join-closed in the closed-extent lattice, including empty joins. -/
noncomputable def equalizerCarrier {I : Context X U} {J : Context Y V} (R Q : Bond I J) :
    JoinClosed I.c where
  closure := I.c_closure
  mem a := I.c a = a ∧ R.rel.F a = Q.rel.F a
  fixed _ h := h.1
  joins S h := by
    refine ⟨I.c_closure.idem _, ?_⟩
    rw [R.F_absorb, Q.F_absorb]
    apply sup_congr
    intro t
    constructor
    · intro ht
      apply Q.rel.join_left S t
      intro a ha
      apply (Q.rel.incidence_iff_le_F a t).mpr
      rw [← (h a ha).2]
      exact (R.rel.incidence_iff_le_F a t).mp (R.rel.lower_left (le_sup S ha) ht)
    · intro ht
      apply R.rel.join_left S t
      intro a ha
      apply (R.rel.incidence_iff_le_F a t).mpr
      rw [(h a ha).2]
      exact (Q.rel.incidence_iff_le_F a t).mp (Q.rel.lower_left (le_sup S ha) ht)

/-- The companion's restriction criterion specialized to a join-closed family. -/
noncomputable def restricted (I : Context X U) (M : JoinClosed I.c) : Context M.Carrier U where
  incidence a t := I.incidence a.val t
  lower_left h hb := I.lower_left h hb
  lower_right := I.lower_right
  join_left S t h := by
    rw [M.sup_val]
    apply (I.close_left _ t).mpr
    exact I.join_left _ t (fun _ ⟨a, ha, he⟩ ↦ he ▸ h a ha)
  join_right a S h := I.join_right a.val S h

theorem restricted_F (I : Context X U) (M : JoinClosed I.c) (a : M.Carrier) :
    (restricted I M).F a = I.F a.val := rfl

theorem restricted_G_le (I : Context X U) (M : JoinClosed I.c) (t : U) :
    ((restricted I M).G t).val ⊑ I.G t := by
  apply (I.incidence_iff_le_G _ _).mp
  exact ((restricted I M).incidence_iff_le_G _ _).mpr rel_refl

theorem restricted_G_eq (I : Context X U) (M : JoinClosed I.c) (t : U)
    (ht : M.mem (I.G t)) : ((restricted I M).G t).val = I.G t := by
  apply rel_antisymm (restricted_G_le I M t)
  have h : (⟨I.G t, ht⟩ : M.Carrier) ⊑ (restricted I M).G t := by
    apply ((restricted I M).incidence_iff_le_G _ _).mp
    exact (I.incidence_iff_le_G _ _).mpr rel_refl
  exact h

/-- Proposition `prop:subcontext-and-left-closure`, with its full equivalence. -/
theorem restricted_G_eq_iff (I : Context X U) (M : JoinClosed I.c) (t : U) :
    ((restricted I M).G t).val = I.G t ↔ M.mem (I.G t) := by
  constructor
  · intro h
    rw [← h]
    exact ((restricted I M).G t).property
  · exact restricted_G_eq I M t

/-- Every restricted object is closed; both inequalities use the actual inherited order. -/
theorem restricted_c (I : Context X U) (M : JoinClosed I.c) (a : M.Carrier) :
    (restricted I M).c a = a := by
  apply Subtype.ext
  apply rel_antisymm
  · have h := restricted_G_le I M ((restricted I M).F a)
    change ((restricted I M).c a).val ⊑ I.c a.val at h
    rw [M.fixed a.val a.property] at h
    exact h
  · exact (restricted I M).le_c a

noncomputable def inclusion (I : Context X U) (M : JoinClosed I.c) : Bond (restricted I M) I where
  rel := restricted I M
  row_closed a := I.FGF a.val
  col_closed := (restricted I M).GFG

variable {Z : Type y} {W : Type z} [CompleteLattice Z] [CompleteLattice W]

/-- Inclusion leaves incoming underlying relations unchanged. -/
theorem inclusion_postcompose (I : Context X U) (M : JoinClosed I.c)
    {L : Context Z W} (P : Bond L (restricted I M)) (a : Z) (t : U) :
    (Bond.comp (inclusion I M) P).rel.incidence a t ↔ P.rel.incidence a t := by
  rw [Bond.comp_incidence]
  change (restricted I M).incidence ((restricted I M).G (P.rel.F a)) t ↔
    P.rel.incidence a t
  rw [(restricted I M).incidence_iff_le_F]
  change t ⊑ (restricted I M).d (P.rel.F a) ↔ P.rel.incidence a t
  rw [P.row_closed, P.rel.incidence_iff_le_F]

theorem inclusion_cancel (I : Context X U) (M : JoinClosed I.c)
    {L : Context Z W} (P N : Bond L (restricted I M))
    (h : Bond.comp (inclusion I M) P = Bond.comp (inclusion I M) N) : P = N := by
  apply Bond.ext
  intro a t
  exact (inclusion_postcompose I M P a t).symm.trans
    ((congrArg (fun B ↦ B.rel.incidence a t) h).to_iff.trans (inclusion_postcompose I M N a t))

variable {I : Context X U} {J : Context Y V}

theorem equalizer_equalizes (R Q : Bond I J) :
    Bond.comp R (inclusion I (equalizerCarrier R Q)) =
      Bond.comp Q (inclusion I (equalizerCarrier R Q)) := by
  apply Bond.ext
  intro a t
  rw [Bond.comp_incidence, Bond.comp_incidence]
  change R.rel.incidence (I.c a.val) t ↔ Q.rel.incidence (I.c a.val) t
  rw [a.property.1, R.rel.incidence_iff_le_F, Q.rel.incidence_iff_le_F, a.property.2]

theorem equalizing_image (R Q : Bond I J) {L : Context Z W} (P : Bond L I)
    (h : Bond.comp R P = Bond.comp Q P) (a : Z) :
    (equalizerCarrier R Q).mem (I.G (P.rel.F a)) := by
  refine ⟨I.GFG _, ?_⟩
  have he := congrArg (fun B ↦ B.rel.F a) h
  rw [Bond.comp_F, Bond.comp_F] at he
  exact he

/-- The mediator has exactly the relation of `P`, with a new target context. -/
noncomputable def equalizerLift (R Q : Bond I J) {L : Context Z W} (P : Bond L I)
    (h : Bond.comp R P = Bond.comp Q P) : Bond L (restricted I (equalizerCarrier R Q)) where
  rel := P.rel
  row_closed a := by
    change I.F (((restricted I (equalizerCarrier R Q)).G (P.rel.F a)).val) = P.rel.F a
    rw [restricted_G_eq I _ _ (equalizing_image R Q P h a)]
    exact P.row_closed a
  col_closed := P.col_closed

theorem equalizer_factorization (R Q : Bond I J) {L : Context Z W} (P : Bond L I)
    (h : Bond.comp R P = Bond.comp Q P) :
    Bond.comp (inclusion I (equalizerCarrier R Q)) (equalizerLift R Q P h) = P := by
  apply Bond.ext
  intro a t
  exact inclusion_postcompose I _ _ a t

/-- Existence and unique factorization for every equalizing bond. -/
theorem bond_equalizer (R Q : Bond I J) {L : Context Z W} (P : Bond L I)
    (h : Bond.comp R P = Bond.comp Q P) :
    ∃ T : Bond L (restricted I (equalizerCarrier R Q)),
      Bond.comp (inclusion I (equalizerCarrier R Q)) T = P ∧
      ∀ S, Bond.comp (inclusion I (equalizerCarrier R Q)) S = P → S = T := by
  refine ⟨equalizerLift R Q P h, equalizer_factorization R Q P h, ?_⟩
  intro S hs
  exact inclusion_cancel I _ S _ (hs.trans (equalizer_factorization R Q P h).symm)

end LimitsChecks
