module

public import BondChecksComparison
public import CharacterizationsChecks.Quotient

/-!
# Separating examples and the concept-context bridge

The finite chain has all joins, not only binary ones. Negative results below are
kernel proofs of quantified impossibility statements, not enumeration outside Lean.
-/

@[expose] public section

namespace BondChecks
noncomputable section
open CharacterizationsChecks Lean.Order Lean.Order.PartialOrder
open Lean.Order.CompleteLattice
open scoped Std.Internal.Order

inductive Three where
  | lo | mid | hi
  deriving DecidableEq

namespace Three

def le : Three → Three → Prop
  | lo, _ => True
  | _, hi => True
  | mid, mid => True
  | _, _ => False

instance : PartialOrder Three where
  rel := le
  rel_refl := by intro a; cases a <;> trivial
  rel_trans := by intro a b c; cases a <;> cases b <;> cases c <;> simp_all [le]
  rel_antisymm := by intro a b; cases a <;> cases b <;> simp_all [le]

noncomputable def joinSet (S : Three → Prop) : Three := by
  classical
  exact if S hi then hi else if S mid then mid else lo

theorem joinSet_spec (S : Three → Prop) : is_sup S (joinSet S) := by
  classical
  intro b
  change le (joinSet S) b ↔ ∀ a, S a → le a b
  unfold joinSet
  split <;> (try split)
  all_goals cases b <;> constructor
  all_goals first
  | intro h a ha; cases a <;> simp_all [le]
  | intro h; have hl := h lo; have hm := h mid; have hh := h hi; simp_all [le]

noncomputable instance : CompleteLattice Three where
  toPartialOrder := inferInstance
  has_sup S := ⟨joinSet S, joinSet_spec S⟩

def flip : Three → Three | lo => hi | mid => mid | hi => lo

def ctx : Context Three Three := Context.ofGalois flip flip (by
  intro a t; cases a <;> cases t <;> simp [flip, PartialOrder.rel, le])

theorem ctx_F (a : Three) : ctx.F a = flip a := Context.ofGalois_F ..
theorem ctx_G (a : Three) : ctx.G a = flip a := Context.ofGalois_G ..

theorem c_identity (a : Three) : ctx.c a = a := by
  change ctx.G (ctx.F a) = a
  rw [ctx_F, ctx_G]
  cases a <;> rfl

theorem d_identity (a : Three) : ctx.d a = a := by
  change ctx.F (ctx.G a) = a
  rw [ctx_G, ctx_F]
  cases a <;> rfl

def rF : Three → Three | lo => hi | mid => mid | hi => mid

def qF : Three → Three | lo => hi | mid => hi | hi => lo

def rBond : Bond ctx ctx := Bond.ofGalois rF qF
  (by intro a t; cases a <;> cases t <;> simp [rF, qF, PartialOrder.rel, le])
  (fun _ ↦ d_identity _) (fun _ ↦ c_identity _)

def qBond : Bond ctx ctx := Bond.ofGalois qF rF
  (by intro a t; cases a <;> cases t <;> simp [rF, qF, PartialOrder.rel, le])
  (fun _ ↦ d_identity _) (fun _ ↦ c_identity _)

theorem r_F (a : Three) : rBond.rel.F a = rF a := Bond.ofGalois_F ..
theorem q_F (a : Three) : qBond.rel.F a = qF a := Bond.ofGalois_F ..

/-- All five columns of the manuscript's chain table, pointwise for every row. -/
theorem chain_table (a : Three) :
    ctx.F a = flip a ∧ rBond.rel.F a = rF a ∧ qBond.rel.F a = qF a ∧
      (Bond.comp qBond rBond).rel.F a = hi ∧
      (Bond.comp rBond qBond).rel.F a = (if a = hi then mid else hi) := by
  rw [Bond.comp_F, Bond.comp_F]
  simp only [r_F, q_F, ctx_F, ctx_G]
  cases a <;> simp [flip, rF, qF]

/-- Existential relational composition includes the missing pair in both orders. -/
theorem ordinary_composition_full (a t : Three) :
    (∃ b, rBond.rel.incidence a b ∧ qBond.rel.incidence b t) ∧
      (∃ b, qBond.rel.incidence a b ∧ rBond.rel.incidence b t) := by
  constructor
  · refine ⟨lo, ?_, ?_⟩
    · rw [rBond.rel.incidence_iff_le_F, r_F]
      cases a <;> trivial
    · rw [qBond.rel.incidence_iff_le_F, q_F]
      cases t <;> trivial
  · refine ⟨lo, ?_, ?_⟩
    · rw [qBond.rel.incidence_iff_le_F, q_F]
      cases a <;> trivial
    · rw [rBond.rel.incidence_iff_le_F, r_F]
      cases t <;> trivial

end Three

/-- The total classical row is not the row of either target point. -/
theorem classical_nonrepresentability :
    ¬ ∃ f : Unit → Bool, ∀ t : Bool, f () = t := by
  intro ⟨f, h⟩
  have he := (h false).symm.trans (h true)
  cases he

/-- This is an infomorphism between total power contexts with lattice-ordered base sets. -/
def nonFullInfo : Info (power (fun (_ : Unit) (_ : Unit) ↦ True))
    (power (fun (_ : Bool) (_ : Unit) ↦ True)) where
  obj _ _ := True
  attr _ _ := True
  law _ _ := ⟨fun _ _ _ _ _ ↦ True.intro, fun _ _ _ _ _ ↦ True.intro⟩

/-- Its object component cannot be the direct image of any point function. -/
theorem power_not_full :
    ¬ ∃ f : Unit → Bool, nonFullInfo.obj = image f := by
  intro ⟨f, h⟩
  have he := congrArg (fun F ↦ F (fun _ ↦ False) false) h
  have hm : image f (fun _ ↦ False) false := Eq.mp he True.intro
  exact hm.elim (fun _ hx ↦ hx.1)

/-- Our typed pair is exactly the companion's typed pair, without extra assumptions. -/
def Info.toHom {X U Y V : Type} [CompleteLattice X] [CompleteLattice U]
    [CompleteLattice Y] [CompleteLattice V] {I : Context X U} {J : Context Y V}
    (a : Info I J) : Hom I J := ⟨a.obj, a.attr, a.law⟩

/-- Equality of induced bonds is exactly the companion concept functor's kernel. -/
theorem common_kernel {X U Y V : Type} [CompleteLattice X] [CompleteLattice U]
    [CompleteLattice Y] [CompleteLattice V] {I : Context X U} {J : Context Y V}
    (a b : Info I J) : a.induced = b.induced ↔ Hom.map a.toHom = Hom.map b.toHom := by
  rw [Info.induced_eq_iff_normalize_eq, ← Hom.equivalent_iff_map_eq]
  constructor
  · intro h
    exact ⟨fun x ↦ congrArg (fun f ↦ f.obj x) h,
      fun t ↦ congrArg (fun f ↦ f.attr t) h⟩
  · intro ⟨hf, hg⟩
    exact Info.ext (funext hf) (funext hg)

end
end BondChecks

namespace BondChecks
open CharacterizationsChecks Lean.Order Lean.Order.PartialOrder
universe u v w x
variable {X : Type u} {U : Type v} {Y : Type w} {V : Type x}
variable [CompleteLattice X] [CompleteLattice U] [CompleteLattice Y] [CompleteLattice V]
variable {I : Context X U} {J : Context Y V}

noncomputable def bondLeft (R : Bond I J) (a : I.Extent) : J.Extent :=
  ⟨J.G (R.rel.F a.val), J.GFG _⟩

noncomputable def bondRight (R : Bond I J) (b : J.Extent) : I.Extent :=
  ⟨R.rel.G (J.F b.val), R.col_closed _⟩

/-- The bond adjunction in the manuscript's closed-extent representation. -/
theorem bond_concept_adjunction (R : Bond I J) : Adjunction (bondLeft R) (bondRight R) := by
  intro a b
  change J.G (R.rel.F a.val) ⊑ b.val ↔ a.val ⊑ R.rel.G (J.F b.val)
  rw [← R.rel.incidence_iff_le_G, R.rel.incidence_iff_le_F]
  constructor
  · intro h
    have he := J.F_antitone h
    change J.F b.val ⊑ J.d (R.rel.F a.val) at he
    rw [R.row_closed] at he
    exact he
  · intro h
    have he := J.G_antitone h
    change J.G (R.rel.F a.val) ⊑ J.c b.val at he
    rw [b.property] at he
    exact he

theorem bondLeft_preservesJoins (R : Bond I J) : PreservesJoins (bondLeft R) :=
  adjunction_preservesJoins (bond_concept_adjunction R)

/-- The classical example's row and column really are closed. -/
theorem classical_counterexample_closed :
    (∀ t : Bool, up (fun x y : Bool ↦ x = y)
      (down (fun x y : Bool ↦ x = y) (fun _ ↦ True)) t ↔ True) ∧
    (∀ a : Unit, down (fun (_ : Unit) (_ : Unit) ↦ False)
      (up (fun (_ : Unit) (_ : Unit) ↦ False) (fun _ ↦ True)) a ↔ True) := by
  simp [up, down]

end BondChecks
