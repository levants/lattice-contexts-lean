module

public import CharacterizationsChecks.ClosedFactorization
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.Hom.CompleteLattice

/-! # The disjointness context of a biframe

The two component frames are presented by injective frame homomorphisms into the total frame.
Joint generation is expressed in its frame normal form: each total element is a join of binary
meets of elements from the two components.
-/

@[expose] public section

namespace CharacterizationsChecks.Biframe

variable {L A B : Type*} [Order.Frame L] [Order.Frame A] [Order.Frame B]

/-- A biframe with explicit inclusions of its two component frames. -/
structure Presentation (L A B : Type*) [Order.Frame L] [Order.Frame A] [Order.Frame B] where
  left : FrameHom A L
  right : FrameHom B L
  left_injective : Function.Injective left
  right_injective : Function.Injective right
  generated : ∀ x : L, x = sSup {z | z ≤ x ∧ ∃ a b, z = left a ⊓ right b}

/-- Every subframe containing both component images contains the whole frame. -/
theorem generates (P : Presentation L A B) (S : Set L)
    (hleft : ∀ a, P.left a ∈ S) (hright : ∀ b, P.right b ∈ S)
    (hinf : ∀ x ∈ S, ∀ y ∈ S, x ⊓ y ∈ S)
    (hsup : ∀ T : Set L, T ⊆ S → sSup T ∈ S) : S = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  rw [P.generated x]
  apply hsup
  rintro _ ⟨_, a, b, rfl⟩
  exact hinf _ (hleft a) _ (hright b)

/-- Give the project order interface the frame's original order and arbitrary joins. -/
noncomputable scoped instance frameLattice (A : Type*) [Order.Frame A] :
    Lean.Order.CompleteLattice A where
  rel := (· ≤ ·)
  rel_refl := le_rfl
  rel_trans := le_trans
  rel_antisymm := le_antisymm
  has_sup S := ⟨sSup (Set.ofPred S), fun _ ↦ sSup_le_iff⟩

/-- Largest member of the embedded component disjoint from the specified total-frame element. -/
noncomputable def relativePseudo (e : FrameHom A L) (x : L) : A :=
  sSup {a | Disjoint x (e a)}

theorem le_relativePseudo_iff (e : FrameHom A L) (x : L) (a : A) :
    a ≤ relativePseudo e x ↔ Disjoint x (e a) := by
  refine ⟨fun ha ↦ ?_, fun h ↦ le_sSup h⟩
  have largest : Disjoint x (e (relativePseudo e x)) := by
    rw [relativePseudo, map_sSup, disjoint_sSup_iff]
    rintro _ ⟨_, h, rfl⟩
    exact h
  exact largest.mono_right (OrderHomClass.mono e ha)

noncomputable def rightPseudo (P : Presentation L A B) (a : A) : B :=
  relativePseudo P.right (P.left a)

noncomputable def leftPseudo (P : Presentation L A B) (b : B) : A :=
  relativePseudo P.left (P.right b)

theorem galois (P : Presentation L A B) (a : A) (b : B) :
    b ≤ rightPseudo P a ↔ a ≤ leftPseudo P b :=
  (le_relativePseudo_iff _ _ _).trans (disjoint_comm.trans (le_relativePseudo_iff _ _ _).symm)

noncomputable def context (P : Presentation L A B) : Context A B :=
  Context.ofGalois (rightPseudo P) (leftPseudo P) (galois P)

theorem incidence (P : Presentation L A B) (a : A) (b : B) :
    (context P).incidence a b ↔ P.left a ⊓ P.right b = ⊥ :=
  (le_relativePseudo_iff P.left (P.right b) a).trans (disjoint_comm.trans disjoint_iff)

theorem context_F (P : Presentation L A B) (a : A) :
    (context P).F a = rightPseudo P a :=
  Context.ofGalois_F (rightPseudo P) (leftPseudo P) (galois P) a

theorem context_G (P : Presentation L A B) (b : B) :
    (context P).G b = leftPseudo P b :=
  Context.ofGalois_G (rightPseudo P) (leftPseudo P) (galois P) b

theorem context_c (P : Presentation L A B) (a : A) :
    (context P).c a = leftPseudo P (rightPseudo P a) := by
  change (context P).G ((context P).F a) = _
  rw [context_F, context_G]

/-- The companion criterion for an arbitrary map between the first components of two biframes. -/
theorem factorization_iff {M C D : Type*} [Order.Frame M] [Order.Frame C] [Order.Frame D]
    (P : Presentation L A B) (Q : Presentation M C D) (f : A → C) :
    (∃ g, IsInfomorphism (context P) (context Q) f g) ↔
      ∃! H : (context P).Extent → (context Q).Extent,
        PreservesJoins H ∧ ∀ a, (context Q).closeExtent (f a) = H ((context P).closeExtent a) :=
  context_factorization_iff (context P) (context Q) f

end CharacterizationsChecks.Biframe
