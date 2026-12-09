module

public import BondChecks
public import Std.Internal.Order.PropLattice

/-!
# Principal ideals, rectangle lifts, and power comparison bonds

Sets are predicates and their lattice order is inclusion. Empty sets and arbitrary
unions are included. This file checks the carrier translations used by the paper.
-/

@[expose] public section

universe u v w x y z
namespace BondChecks
open CharacterizationsChecks Lean.Order Lean.Order.PartialOrder
open Lean.Order.CompleteLattice
open scoped Std.Internal.Order

variable {X : Type u} {U : Type v} {Y : Type w} {V : Type x}
variable [CompleteLattice X] [CompleteLattice U] [CompleteLattice Y] [CompleteLattice V]

/-- Classical derivation on the underlying sets. -/
def up {A : Type u} {B : Type v} (R : A → B → Prop) (S : A → Prop) : B → Prop :=
  fun b ↦ ∀ a, S a → R a b

def down {A : Type u} {B : Type v} (R : A → B → Prop) (T : B → Prop) : A → Prop :=
  fun a ↦ ∀ b, T b → R a b

theorem up_principal (I : Context X U) (S : X → Prop) (t : U) :
    up I.incidence S t ↔ t ⊑ I.F (Sup S) := by
  constructor
  · intro h
    exact (I.incidence_iff_le_F _ _).mp (I.join_left S t h)
  · intro h a ha
    exact I.lower_left (le_sup S ha) ((I.incidence_iff_le_F _ _).mpr h)

theorem down_principal (I : Context X U) (S : U → Prop) (a : X) :
    down I.incidence S a ↔ a ⊑ I.G (Sup S) :=
  up_principal I.transpose S a

theorem sup_incidence_row (I : Context X U) (a : X) : Sup (I.incidence a) = I.F a := rfl

theorem double_up_principal (I : Context X U) (S : U → Prop) (t : U) :
    up I.incidence (down I.incidence S) t ↔ t ⊑ I.d (Sup S) := by
  rw [up_principal]
  have hs : Sup (down I.incidence S) = I.G (Sup S) :=
    (sup_congr (down_principal I S)).trans (sup_principal _)
  rw [hs]
  rfl

theorem double_down_principal (I : Context X U) (S : X → Prop) (a : X) :
    down I.incidence (up I.incidence S) a ↔ a ⊑ I.c (Sup S) :=
  double_up_principal I.transpose S a

/-- Classical closed fibers imply the exact lattice-theoretic bond axioms. -/
noncomputable def bondOfClassical (I : Context X U) (J : Context Y V) (R : X → V → Prop)
    (hr : ∀ a t, up J.incidence (down J.incidence (R a)) t ↔ R a t)
    (hc : ∀ t a, down I.incidence (up I.incidence (fun x ↦ R x t)) a ↔ R a t) :
    Bond I J := by
  have row (a : X) (t : V) : R a t ↔ t ⊑ J.d (Sup (R a)) :=
    (hr a t).symm.trans (double_up_principal J (R a) t)
  have col (a : X) (t : V) : R a t ↔ a ⊑ I.c (Sup (fun x ↦ R x t)) :=
    (hc t a).symm.trans (double_down_principal I (fun x ↦ R x t) a)
  exact Bond.ofGalois (fun a ↦ J.d (Sup (R a)))
    (fun t ↦ I.c (Sup (fun x ↦ R x t)))
    (fun a t ↦ (row a t).symm.trans (col a t))
    (fun a ↦ J.d_closure.idem _) (fun t ↦ I.c_closure.idem _)

theorem bondOfClassical_incidence (I : Context X U) (J : Context Y V) (R : X → V → Prop)
    (hr : ∀ a t, up J.incidence (down J.incidence (R a)) t ↔ R a t)
    (hc : ∀ t a, down I.incidence (up I.incidence (fun x ↦ R x t)) a ↔ R a t)
    (a : X) (t : V) :
    (bondOfClassical I J R hr hc).rel.incidence a t ↔ R a t :=
  (double_down_principal I (fun x ↦ R x t) a).symm.trans (hc t a)

theorem bond_classical_rows {I : Context X U} {J : Context Y V} (R : Bond I J) (a : X) (t : V) :
    up J.incidence (down J.incidence (R.rel.incidence a)) t ↔ R.rel.incidence a t := by
  rw [double_up_principal, sup_incidence_row, R.row_closed, R.rel.incidence_iff_le_F]

theorem bond_classical_columns {I : Context X U} {J : Context Y V} (R : Bond I J)
    (a : X) (t : V) :
    down I.incidence (up I.incidence (fun x ↦ R.rel.incidence x t)) a ↔
      R.rel.incidence a t := by
  rw [double_down_principal]
  change a ⊑ I.c (R.rel.G t) ↔ R.rel.incidence a t
  rw [R.col_closed, R.rel.incidence_iff_le_G]

theorem classical_composition {I : Context X U} {J : Context Y V} (R : Bond I J)
    {Z : Type y} {W : Type z} [CompleteLattice Z] [CompleteLattice W]
    {K : Context Z W} (Q : Bond J K) (a : X) (t : W) :
    (∀ b, down J.incidence (R.rel.incidence a) b → Q.rel.incidence b t) ↔
      (Bond.comp Q R).rel.incidence a t := by
  rw [Bond.comp_incidence]
  constructor
  · intro h
    exact h _ ((down_principal J (R.rel.incidence a) _).mpr rel_refl)
  · intro h b hb
    exact Q.rel.lower_left ((down_principal J (R.rel.incidence a) b).mp hb) h

/-- Union is the supremum of predicates; no nonempty-family condition. -/
theorem sup_predicate {A : Type u} (S : (A → Prop) → Prop) (x : A) :
    Sup S x ↔ ∃ B, S B ∧ B x := by
  constructor
  · have hb : Sup S ⊑ (fun y ↦ ∃ B, S B ∧ B y) :=
      sup_le S (fun B hB y hy ↦ ⟨B, hB, hy⟩)
    exact hb x
  · intro ⟨B, hB, hx⟩
    exact le_sup S hB x hx

def power {A : Type u} {B : Type v} (R : A → B → Prop) : Context (A → Prop) (B → Prop) where
  incidence S T := ∀ a, S a → ∀ b, T b → R a b
  lower_left h hR a ha := hR a (h a ha)
  lower_right h hR a ha b hb := hR a ha b (h b hb)
  join_left S B h a ha := by
    obtain ⟨A, hA, ha⟩ := (sup_predicate S a).mp ha
    exact h A hA a ha
  join_right A S h a ha b hb := by
    obtain ⟨B, hB, hb⟩ := (sup_predicate S b).mp hb
    exact h B hB a ha b hb

theorem power_F {A : Type u} {B : Type v} (R : A → B → Prop) (S : A → Prop) :
    (power R).F S = up R S := by
  apply rel_antisymm
  · exact sup_le _ (fun T hT b hb a ha ↦ hT a ha b hb)
  · exact le_sup _ (fun a ha b hb ↦ hb a ha)

theorem power_G {A : Type u} {B : Type v} (R : A → B → Prop) (T : B → Prop) :
    (power R).G T = down R T := by
  apply rel_antisymm
  · exact sup_le _ (fun S hS a ha b hb ↦ hS a ha b hb)
  · exact le_sup _ (fun a ha b hb ↦ ha b hb)

/-- Singleton recovery for every Galois ideal between powersets, including empty carriers. -/
theorem singleton_determination {A : Type u} {B : Type v}
    (R : Context (A → Prop) (B → Prop)) (S : A → Prop) (T : B → Prop) :
    R.incidence S T ↔ ∀ a, S a → ∀ b, T b →
      R.incidence (fun x ↦ x = a) (fun y ↦ y = b) := by
  constructor
  · intro h a ha b hb
    exact R.lower_right (fun _ he ↦ he ▸ hb)
      (R.lower_left (fun _ he ↦ he ▸ ha) h)
  · intro h
    have hs : Sup (fun C ↦ ∃ a, S a ∧ C = (fun x ↦ x = a)) = S := by
      apply funext
      intro x
      apply propext
      rw [sup_predicate]
      constructor
      · intro ⟨C, ⟨a, ha, he⟩, hx⟩
        subst C
        exact hx ▸ ha
      · intro hx
        exact ⟨(fun a ↦ a = x), ⟨x, hx, rfl⟩, rfl⟩
    have ht : Sup (fun C ↦ ∃ b, T b ∧ C = (fun y ↦ y = b)) = T := by
      apply funext
      intro y
      apply propext
      rw [sup_predicate]
      constructor
      · intro ⟨C, ⟨b, hb, he⟩, hy⟩
        subst C
        exact hy ▸ hb
      · intro hy
        exact ⟨(fun b ↦ b = y), ⟨y, hy, rfl⟩, rfl⟩
    rw [← hs, ← ht]
    apply R.join_left
    intro C ⟨a, ha, he⟩
    subst C
    apply R.join_right
    intro D ⟨b, hb, he⟩
    subst D
    exact h a ha b hb

end BondChecks

namespace BondChecks
open CharacterizationsChecks Lean.Order Lean.Order.PartialOrder
open Lean.Order.CompleteLattice
open scoped Std.Internal.Order

variable {X : Type u} {U : Type v} {Y : Type w} {V : Type x}
variable [CompleteLattice X] [CompleteLattice U] [CompleteLattice Y] [CompleteLattice V]

theorem power_d (I : Context X U) (S : U → Prop) (t : U) :
    (power I.incidence).d S t ↔ t ⊑ I.d (Sup S) := by
  change (power I.incidence).F ((power I.incidence).G S) t ↔ _
  rw [power_G, power_F]
  exact double_up_principal I S t

theorem power_c (I : Context X U) (S : X → Prop) (a : X) :
    (power I.incidence).c S a ↔ a ⊑ I.c (Sup S) := by
  change (power I.incidence).G ((power I.incidence).F S) a ↔ _
  rw [power_F, power_G]
  exact double_down_principal I S a

theorem sup_up (I : Context X U) (S : X → Prop) : Sup (up I.incidence S) = I.F (Sup S) :=
  (sup_congr (up_principal I S)).trans (sup_principal _)

theorem sup_down (I : Context X U) (T : U → Prop) : Sup (down I.incidence T) = I.G (Sup T) :=
  (sup_congr (down_principal I T)).trans (sup_principal _)

/-- The canonical comparison from a context to the power of its underlying context. -/
noncomputable def lambda (I : Context X U) : Bond I (power I.incidence) :=
  Bond.ofGalois I.incidence (fun S ↦ I.G (Sup S))
    (fun a T ↦ by
      change (∀ t, T t → I.incidence a t) ↔ a ⊑ I.G (Sup T)
      exact down_principal I T a)
    (fun a ↦ by
      apply funext
      intro t
      apply propext
      rw [power_d, sup_incidence_row]
      change t ⊑ I.F (I.G (I.F a)) ↔ I.incidence a t
      rw [I.FGF]
      exact (I.incidence_iff_le_F a t).symm)
    (fun T ↦ I.GFG _)

theorem lambda_F (I : Context X U) (a : X) : (lambda I).rel.F a = I.incidence a :=
  Bond.ofGalois_F ..

theorem lambda_incidence (I : Context X U) (a : X) (T : U → Prop) :
    (lambda I).rel.incidence a T ↔ ∀ t, T t → I.incidence a t :=
  (down_principal I T a).symm

noncomputable def rho (I : Context X U) : Bond (power I.incidence) I :=
  Bond.ofGalois (fun S ↦ I.F (Sup S)) (fun t a ↦ I.incidence a t)
    (fun S t ↦ (up_principal I S t).symm)
    (fun S ↦ I.FGF _)
    (fun t ↦ by
      apply funext
      intro a
      apply propext
      rw [power_c]
      change a ⊑ I.G (I.F (I.G t)) ↔ I.incidence a t
      rw [I.GFG, I.incidence_iff_le_G])

theorem rho_F (I : Context X U) (S : X → Prop) : (rho I).rel.F S = I.F (Sup S) :=
  Bond.ofGalois_F ..

theorem rho_incidence (I : Context X U) (S : X → Prop) (t : U) :
    (rho I).rel.incidence S t ↔ up I.incidence S t := Iff.rfl

theorem rho_lambda (I : Context X U) : Bond.comp (rho I) (lambda I) = Bond.id I := by
  apply Bond.ext
  intro a t
  rw [Bond.comp_incidence, lambda_F, power_G, rho_incidence, up_principal, sup_down]
  change t ⊑ I.F (I.G (I.F a)) ↔ I.incidence a t
  rw [I.FGF, I.incidence_iff_le_F]

theorem lambda_rho (I : Context X U) :
    Bond.comp (lambda I) (rho I) = Bond.id (power I.incidence) := by
  apply Bond.ext
  intro S T
  rw [Bond.comp_incidence, rho_F, lambda_incidence]
  change (∀ t, T t → I.incidence (I.c (Sup S)) t) ↔ (power I.incidence).incidence S T
  constructor
  · intro h a ha t ht
    exact I.lower_left (le_sup S ha) ((I.close_left _ _).mp (h t ht))
  · intro h t ht
    exact (I.close_left _ _).mpr (I.join_left S t (fun a ha ↦ h a ha t ht))

namespace Bond
variable {I : Context X U} {J : Context Y V}

/-- Rectangle lifting on both powersets. -/
noncomputable def rectangle (R : Bond I J) : Bond (power I.incidence) (power J.incidence) where
  rel := power R.rel.incidence
  row_closed S := by
    rw [power_F]
    apply funext
    intro t
    apply propext
    rw [power_d, sup_up, R.row_closed]
    exact (up_principal R.rel S t).symm
  col_closed T := by
    rw [power_G]
    apply funext
    intro a
    apply propext
    rw [power_c, sup_down, R.col_closed]
    exact (down_principal R.rel T a).symm

theorem rectangle_singleton (R : Bond I J) (a : X) (t : V) :
    R.rectangle.rel.incidence (fun x ↦ x = a) (fun v ↦ v = t) ↔ R.rel.incidence a t := by
  constructor
  · exact fun h ↦ h a rfl t rfl
  · intro h x hx v hv
    exact hx ▸ hv ▸ h

/-- The rectangle lift loses no bond. -/
theorem rectangle_faithful (R Q : Bond I J) (h : R.rectangle = Q.rectangle) : R = Q := by
  apply ext
  intro a t
  rw [← rectangle_singleton R a t, ← rectangle_singleton Q a t, h]

/-- Naturality of the power comparison, on all subsets. -/
theorem lambda_natural (R : Bond I J) :
    comp R.rectangle (lambda I) = comp (lambda J) R := by
  apply ext
  intro a T
  rw [comp_incidence, comp_incidence, lambda_F, power_G, lambda_incidence]
  change (∀ b, down I.incidence (I.incidence a) b → ∀ t, T t → R.rel.incidence b t) ↔
    ∀ t, T t → J.incidence (J.G (R.rel.F a)) t
  have row (t : V) : J.incidence (J.G (R.rel.F a)) t ↔ R.rel.incidence a t := by
    rw [J.incidence_iff_le_F]
    change t ⊑ J.d (R.rel.F a) ↔ _
    rw [R.row_closed, R.rel.incidence_iff_le_F]
  constructor
  · intro h t ht
    apply (row t).mpr
    exact h a (fun u hu ↦ hu) t ht
  · intro h b hb t ht
    have bound : b ⊑ I.c a := (down_principal I (I.incidence a) b).mp hb
    exact R.rel.lower_left bound ((R.absorb_left a t).mpr ((row t).mp (h t ht)))

end Bond
end BondChecks

namespace BondChecks
open CharacterizationsChecks Lean.Order Lean.Order.PartialOrder
open scoped Std.Internal.Order

variable {X : Type u} {U : Type v} {Y : Type w} {V : Type x}
variable [CompleteLattice X] [CompleteLattice U] [CompleteLattice Y] [CompleteLattice V]

/-- Every target admits two distinct maps from this fixed universal source. -/
def universalSource : Context (Empty → Prop) (Unit → Prop) := power (fun _ _ ↦ True)

noncomputable def constantInfo (J : Context Y V) (S : Unit → Prop) : Info universalSource J where
  obj _ := Sup (fun _ ↦ False)
  attr _ := S
  law _ t := by
    constructor
    · intro _
      exact J.join_left (fun _ ↦ False) t (fun _ h ↦ False.elim h)
    · intro _ a
      exact Empty.elim a

theorem no_terminal_candidate (J : Context Y V) :
    ∃ a b : Info universalSource J, a ≠ b := by
  refine ⟨constantInfo J (fun _ ↦ False), constantInfo J (fun _ ↦ True), ?_⟩
  intro he
  have h := congrArg (fun f : Info universalSource J ↦ f.attr (Sup (fun _ ↦ False)) ()) he
  change False = True at h
  exact (Eq.mpr h True.intro)

/-- Row profiles are equal exactly when their closure representatives agree. -/
theorem row_profile_iff (I : Context X U) (a b : X) :
    (∀ t, I.incidence a t ↔ I.incidence b t) ↔ I.c a = I.c b := by
  constructor
  · intro h
    exact congrArg I.G (sup_congr h)
  · intro h t
    exact (I.close_left a t).symm.trans
      ((congrArg (fun x ↦ I.incidence x t) h).to_iff.trans (I.close_left b t))

/-- Column profiles give the other half of biextensional collapse. -/
theorem column_profile_iff (I : Context X U) (s t : U) :
    (∀ a, I.incidence a s ↔ I.incidence a t) ↔ I.d s = I.d t :=
  row_profile_iff I.transpose s t

end BondChecks

namespace BondChecks.Bond
open CharacterizationsChecks Lean.Order Lean.Order.PartialOrder
open scoped Std.Internal.Order

universe a b c d e f
variable {X : Type a} {U : Type b} {Y : Type c} {V : Type d} {Z : Type e} {W : Type f}
variable [CompleteLattice X] [CompleteLattice U] [CompleteLattice Y] [CompleteLattice V]
variable [CompleteLattice Z] [CompleteLattice W]
variable {I : Context X U} {J : Context Y V} {K : Context Z W}

theorem rectangle_id (I : Context X U) : (id I).rectangle = id (power I.incidence) := rfl

theorem rectangle_comp (Q : Bond J K) (R : Bond I J) :
    (comp Q R).rectangle = comp Q.rectangle R.rectangle := by
  apply ext
  intro S T
  rw [singleton_determination, singleton_determination]
  apply forall_congr'
  intro a
  apply imp_congr_right
  intro _
  apply forall_congr'
  intro t
  apply imp_congr_right
  intro _
  rw [rectangle_singleton, ← classical_composition R Q a t, comp_incidence]
  change (∀ b, down J.incidence (R.rel.incidence a) b → Q.rel.incidence b t) ↔
    (power Q.rel.incidence).incidence
      ((power J.incidence).G ((power R.rel.incidence).F (fun x ↦ x = a))) (fun w ↦ w = t)
  have hs : (power R.rel.incidence).F (fun x ↦ x = a) = R.rel.incidence a := by
    rw [power_F]
    exact funext (fun v ↦ propext ⟨fun h ↦ h a rfl, fun h x hx ↦ hx ▸ h⟩)
  rw [hs, power_G]
  exact ⟨fun h b hb w hw ↦ hw ▸ h b hb, fun h b hb ↦ h b hb t rfl⟩

theorem rectangle_conjugation (R : Bond I J) :
    R.rectangle = comp (comp (lambda J) R) (rho I) := by
  have h := congrArg (fun Q ↦ comp Q (rho I)) (lambda_natural R)
  rw [← assoc, lambda_rho, comp_id] at h
  exact h

/-- Explicit inverse on hom-sets: full faithfulness of the rectangle functor. -/
theorem rectangle_full (Q : Bond (power I.incidence) (power J.incidence)) :
    (comp (rho J) (comp Q (lambda I))).rectangle = Q := by
  rw [rectangle_conjugation]
  rw [assoc, assoc, lambda_rho, id_comp, ← assoc, lambda_rho, comp_id]

end BondChecks.Bond

namespace BondChecks
open CharacterizationsChecks Lean.Order Lean.Order.PartialOrder
universe a b c d
variable {X : Type a} {U : Type b} {Y : Type c} {V : Type d}
variable [CompleteLattice X] [CompleteLattice U] [CompleteLattice Y] [CompleteLattice V]
variable {I : Context X U} {J : Context Y V}

/-- Relational right lifting is the principal relation generated by the object component. -/
theorem back_diagonal_left (R : Bond I J) (x : X) (y : Y) :
    (∀ t, R.rel.incidence x t → J.incidence y t) ↔ y ⊑ R.representative.obj x :=
  down_principal J (R.rel.incidence x) y

/-- Relational right extension is the principal relation generated by the attribute component. -/
theorem back_diagonal_right (R : Bond I J) (t : V) (s : U) :
    (∀ x, R.rel.incidence x t → I.incidence x s) ↔ s ⊑ R.representative.attr t :=
  up_principal I (fun x ↦ R.rel.incidence x t) s

/-- Dual bonds are precisely bonds into the transposed target, with the two object closures. -/
def IsDualBond (I : Context X U) (J : Context Y V) (R : Context X Y) : Prop :=
  (∀ x, J.c (R.F x) = R.F x) ∧ (∀ y, I.c (R.G y) = R.G y)

theorem dual_bond_iff (R : Context X Y) :
    IsDualBond I J R ↔ ∃ b : Bond I J.transpose, b.rel = R := by
  constructor
  · intro ⟨hr, hc⟩
    exact ⟨⟨R, hr, hc⟩, rfl⟩
  · intro ⟨b, hb⟩
    subst R
    exact ⟨b.row_closed, b.col_closed⟩

theorem dual_bond_symmetry (R : Context X Y) :
    IsDualBond I J R ↔ IsDualBond J I R.transpose :=
  ⟨fun ⟨hr, hc⟩ ↦ ⟨hc, hr⟩, fun ⟨hc, hr⟩ ↦ ⟨hr, hc⟩⟩

end BondChecks
