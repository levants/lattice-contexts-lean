module

public import CharacterizationsChecks.Biframe

/-! # The consistency axioms of a d-frame and their completion criterion -/

@[expose] public section

namespace CharacterizationsChecks.DFrameConsistency

open scoped CharacterizationsChecks.Biframe

variable {A B C D : Type*} [Order.Frame A] [Order.Frame B] [Order.Frame C] [Order.Frame D]

/-- The consistency part of the d-frame axioms. The product order is the information order.
The two logical lattice operations use the reverse order in the second coordinate. -/
structure Consistency (A B : Type*) [Order.Frame A] [Order.Frame B] where
  con : Set (A × B)
  lower : IsLowerSet con
  true_mem : (⊤, ⊥) ∈ con
  false_mem : (⊥, ⊤) ∈ con
  logicalJoin : ∀ p ∈ con, ∀ q ∈ con, (p.1 ⊔ q.1, p.2 ⊓ q.2) ∈ con
  logicalMeet : ∀ p ∈ con, ∀ q ∈ con, (p.1 ⊓ q.1, p.2 ⊔ q.2) ∈ con
  directedSup : ∀ S : Set (A × B), S.Nonempty → S ⊆ con → DirectedOn (· ≤ ·) S → sSup S ∈ con

/-- Completing the consistency data with totality and the balance axiom gives a d-frame. -/
structure Presentation (A B : Type*) [Order.Frame A] [Order.Frame B] extends Consistency A B where
  tot : Set (A × B)
  upper : IsUpperSet tot
  true_total : (⊤, ⊥) ∈ tot
  false_total : (⊥, ⊤) ∈ tot
  totalJoin : ∀ p ∈ tot, ∀ q ∈ tot, (p.1 ⊔ q.1, p.2 ⊓ q.2) ∈ tot
  totalMeet : ∀ p ∈ tot, ∀ q ∈ tot, (p.1 ⊓ q.1, p.2 ⊔ q.2) ∈ tot
  balance : ∀ p ∈ con, ∀ q ∈ tot, p.1 = q.1 ∨ p.2 = q.2 → p ≤ q

/-- Each column is directed and contains bottom. Its join therefore still belongs to it. -/
theorem column_join (P : Consistency A B) (S : A → Prop) (b : B)
    (h : ∀ a, S a → (a, b) ∈ P.con) : (Sup S, b) ∈ P.con := by
  let T : Set (A × B) := {p | p ∈ P.con ∧ p.2 = b}
  have hb : (⊥, b) ∈ T :=
    ⟨P.lower (show (⊥, b) ≤ (⊥, ⊤) from ⟨le_rfl, le_top⟩) P.false_mem, rfl⟩
  have hd : DirectedOn (· ≤ ·) T := by
    rintro ⟨x, y⟩ ⟨hx, rfl⟩ ⟨z, w⟩ ⟨hz, hw⟩
    change w = y at hw
    subst w
    exact ⟨(x ⊔ z, y), ⟨by simpa using P.logicalJoin _ hx _ hz, rfl⟩,
      ⟨le_sup_left, le_rfl⟩, ⟨le_sup_right, le_rfl⟩⟩
  refine P.lower ?_ (P.directedSup T ⟨_, hb⟩ (fun _ hp ↦ hp.1) hd)
  refine ⟨Lean.Order.sup_le S (fun a ha ↦ ?_), (le_sSup hb).2⟩
  exact (le_sSup (show (a, b) ∈ T from ⟨h a ha, rfl⟩)).1

/-- The logical meet gives binary joins within a row. Directed closure gives arbitrary joins. -/
theorem row_join (P : Consistency A B) (a : A) (S : B → Prop)
    (h : ∀ b, S b → (a, b) ∈ P.con) : (a, Sup S) ∈ P.con := by
  let T : Set (A × B) := {p | p ∈ P.con ∧ p.1 = a}
  have ha : (a, ⊥) ∈ T :=
    ⟨P.lower (show (a, ⊥) ≤ (⊤, ⊥) from ⟨le_top, le_rfl⟩) P.true_mem, rfl⟩
  have hd : DirectedOn (· ≤ ·) T := by
    rintro ⟨x, y⟩ ⟨hy, rfl⟩ ⟨z, w⟩ ⟨hw, hz⟩
    change z = x at hz
    subst z
    exact ⟨(x, y ⊔ w), ⟨by simpa using P.logicalMeet _ hy _ hw, rfl⟩,
      ⟨le_rfl, le_sup_left⟩, ⟨le_rfl, le_sup_right⟩⟩
  refine P.lower ?_ (P.directedSup T ⟨_, ha⟩ (fun _ hp ↦ hp.1) hd)
  refine ⟨(le_sSup ha).1, Lean.Order.sup_le S (fun b hb ↦ ?_)⟩
  exact (le_sSup (show (a, b) ∈ T from ⟨h b hb, rfl⟩)).2

def context (P : Consistency A B) : Context A B where
  incidence a b := (a, b) ∈ P.con
  lower_left h := P.lower ⟨h, le_rfl⟩
  lower_right h := P.lower ⟨le_rfl, h⟩
  join_left := column_join P
  join_right := row_join P

/-- The two pseudocomplements are the largest consistent elements in the opposite components. -/
theorem polar_bounds (P : Consistency A B) (a : A) (b : B) :
    ((a, b) ∈ P.con ↔ b ≤ (context P).F a) ∧ ((a, b) ∈ P.con ↔ a ≤ (context P).G b) :=
  ⟨(context P).incidence_iff_le_F a b, (context P).incidence_iff_le_G a b⟩

/-- The extent closure applies the two consistency pseudocomplements in succession. -/
theorem extent_closure (P : Consistency A B) (a : A) :
    (context P).c a = (context P).G ((context P).F a) := rfl

theorem factorization_iff (P : Presentation A B) (Q : Presentation C D) (f : A → C) :
    let I := context P.toConsistency
    let J := context Q.toConsistency
    (∃ g, IsInfomorphism I J f g) ↔
      ∃! H : I.Extent → J.Extent,
        PreservesJoins H ∧ ∀ a, J.closeExtent (f a) = H (I.closeExtent a) :=
  context_factorization_iff _ _ _

end CharacterizationsChecks.DFrameConsistency
