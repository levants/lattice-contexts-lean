module

public import BondChecksExamples

/-!
# Classical bonds and functional lifts

All base carriers are arbitrary sets, including empty sets. Classical closures are
exactly double derivation; `power_F` and `power_G` identify the notation below.
No completeness assumption is made on a classical carrier.
-/

@[expose] public section

universe u v w x y z
namespace BondChecks
open CharacterizationsChecks Lean.Order Lean.Order.PartialOrder
open scoped Std.Internal.Order

/-- Closed classical rows and columns, with no order on point carriers. -/
structure ClassicalBond {X : Type u} {U : Type v} {Y : Type w} {V : Type x}
    (M : X → U → Prop) (N : Y → V → Prop) where
  rel : X → V → Prop
  row_closed : ∀ a, (power N).d (rel a) = rel a
  col_closed : ∀ t, (power M).c (fun a ↦ rel a t) = (fun a ↦ rel a t)

namespace ClassicalBond
variable {X : Type u} {U : Type v} {Y : Type w} {V : Type x} {Z : Type y} {W : Type z}
variable {M : X → U → Prop} {N : Y → V → Prop} {L : Z → W → Prop}

theorem ext {R Q : ClassicalBond M N} (h : ∀ a t, R.rel a t ↔ Q.rel a t) : R = Q := by
  have he : R.rel = Q.rel := funext (fun a ↦ funext (fun t ↦ propext (h a t)))
  cases R
  cases Q
  cases he
  rfl

/-- The full forward implication of the classical/lattice power correspondence. -/
noncomputable def lift (R : ClassicalBond M N) : Bond (power M) (power N) where
  rel := power R.rel
  row_closed S := by
    rw [power_F]
    apply rel_antisymm
    · intro t ht a ha
      have hs : up R.rel S ⊑ R.rel a := fun t h ↦ h a ha
      have hc := (power N).d_closure.mono _ _ hs
      rw [R.row_closed] at hc
      exact hc t ht
    · exact (power N).d_closure.extensive _
  col_closed T := by
    rw [power_G]
    apply rel_antisymm
    · intro a ha t ht
      have hs : down R.rel T ⊑ (fun x ↦ R.rel x t) := fun x h ↦ h t ht
      have hc := (power M).c_closure.mono _ _ hs
      rw [R.col_closed] at hc
      exact hc a ha
    · exact (power M).c_closure.extensive _

theorem lift_singleton (R : ClassicalBond M N) (a : X) (t : V) :
    R.lift.rel.incidence (fun x ↦ x = a) (fun v ↦ v = t) ↔ R.rel a t :=
  ⟨fun h ↦ h a rfl t rfl, fun h _ hx _ hv ↦ hx ▸ hv ▸ h⟩

theorem singleton_row (R : Bond (power M) (power N)) (a : X) (t : V) :
    R.rel.F (fun x ↦ x = a) t ↔ R.rel.incidence (fun x ↦ x = a) (fun v ↦ v = t) := by
  constructor
  · intro h
    exact (R.rel.incidence_iff_le_F _ _).mpr (fun v hv ↦ hv ▸ h)
  · intro h
    exact (R.rel.incidence_iff_le_F _ _).mp h t rfl

theorem singleton_column (R : Bond (power M) (power N)) (a : X) (t : V) :
    R.rel.G (fun v ↦ v = t) a ↔ R.rel.incidence (fun x ↦ x = a) (fun v ↦ v = t) := by
  constructor
  · intro h
    exact (R.rel.incidence_iff_le_G _ _).mpr (fun x hx ↦ hx ▸ h)
  · intro h
    exact (R.rel.incidence_iff_le_G _ _).mp h a rfl

/-- Singleton recovery also recovers both classical closed-fiber conditions. -/
noncomputable def recover (R : Bond (power M) (power N)) : ClassicalBond M N where
  rel a t := R.rel.incidence (fun x ↦ x = a) (fun v ↦ v = t)
  row_closed a := by
    have he : (fun t ↦ R.rel.incidence (fun x ↦ x = a) (fun v ↦ v = t)) =
        R.rel.F (fun x ↦ x = a) :=
      funext (fun t ↦ propext (singleton_row R a t).symm)
    rw [he]
    exact R.row_closed _
  col_closed t := by
    have he : (fun a ↦ R.rel.incidence (fun x ↦ x = a) (fun v ↦ v = t)) =
        R.rel.G (fun v ↦ v = t) :=
      funext (fun a ↦ propext (singleton_column R a t).symm)
    rw [he]
    exact R.col_closed _

theorem recover_lift (R : ClassicalBond M N) : recover R.lift = R :=
  ext (lift_singleton R)

theorem lift_recover (R : Bond (power M) (power N)) : (recover R).lift = R := by
  apply Bond.ext
  intro S T
  exact (singleton_determination R.rel S T).symm

theorem lift_injective {R Q : ClassicalBond M N} (h : R.lift = Q.lift) : R = Q := by
  have he := congrArg recover h
  rw [recover_lift, recover_lift] at he
  exact he

noncomputable def id (M : X → U → Prop) : ClassicalBond M M := recover (Bond.id (power M))

noncomputable def comp (Q : ClassicalBond N L) (R : ClassicalBond M N) : ClassicalBond M L :=
  recover (Bond.comp Q.lift R.lift)

theorem lift_id (M : X → U → Prop) : (id M).lift = Bond.id (power M) := lift_recover _
theorem lift_comp (Q : ClassicalBond N L) (R : ClassicalBond M N) :
    (comp Q R).lift = Bond.comp Q.lift R.lift := lift_recover _

theorem id_incidence (M : X → U → Prop) (a : X) (t : U) : (id M).rel a t ↔ M a t :=
  ⟨fun h ↦ h a rfl t rfl, fun h _ hx _ hv ↦ hx ▸ hv ▸ h⟩

/-- The lifted definition agrees with the manuscript's universal classical composition. -/
theorem comp_incidence (Q : ClassicalBond N L) (R : ClassicalBond M N) (a : X) (t : W) :
    (comp Q R).rel a t ↔ ∀ b, down N (R.rel a) b → Q.rel b t := by
  change (Bond.comp Q.lift R.lift).rel.incidence (fun x ↦ x = a) (fun w ↦ w = t) ↔ _
  rw [Bond.comp_incidence]
  have he : R.lift.rel.F (fun x ↦ x = a) = R.rel a :=
    (power_F R.rel _).trans
      (funext (fun v ↦ propext ⟨fun h ↦ h a rfl, fun h x hx ↦ hx ▸ h⟩))
  rw [he, power_G]
  exact ⟨fun h b hb ↦ h b hb t rfl, fun h b hb w hw ↦ hw ▸ h b hb⟩

theorem id_comp (R : ClassicalBond M N) : comp (id N) R = R := by
  apply lift_injective
  rw [lift_comp, lift_id, Bond.id_comp]

theorem comp_id (R : ClassicalBond M N) : comp R (id M) = R := by
  apply lift_injective
  rw [lift_comp, lift_id, Bond.comp_id]

theorem assoc {A : Type u} {B : Type v} {P : A → B → Prop}
    (R : ClassicalBond M N) (Q : ClassicalBond N L) (S : ClassicalBond L P) :
    comp S (comp Q R) = comp (comp S Q) R := by
  apply lift_injective
  rw [lift_comp, lift_comp, lift_comp, lift_comp, Bond.assoc]

end ClassicalBond

/-- Raw functional infomorphisms on arbitrary classical contexts. -/
structure PointInfo {X : Type u} {U : Type v} {Y : Type w} {V : Type x}
    (M : X → U → Prop) (N : Y → V → Prop) where
  obj : X → Y
  attr : V → U
  law : ∀ a t, M a (attr t) ↔ N (obj a) t

namespace PointInfo
variable {X : Type u} {U : Type v} {Y : Type w} {V : Type x} {Z : Type y} {W : Type z}
variable {M : X → U → Prop} {N : Y → V → Prop} {L : Z → W → Prop}

theorem ext {a b : PointInfo M N} (hf : a.obj = b.obj) (hg : a.attr = b.attr) : a = b := by
  cases a; cases b; cases hf; cases hg; rfl

def id (M : X → U → Prop) : PointInfo M M := ⟨fun a ↦ a, fun t ↦ t, fun _ _ ↦ Iff.rfl⟩
def comp (b : PointInfo N L) (a : PointInfo M N) : PointInfo M L :=
  ⟨fun x ↦ b.obj (a.obj x), fun t ↦ a.attr (b.attr t),
    fun x t ↦ (a.law x (b.attr t)).trans (b.law (a.obj x) t)⟩

theorem image_id {A : Type u} : image (fun x : A ↦ x) = (fun S ↦ S) := by
  apply funext; intro S; apply funext; intro a; apply propext
  exact ⟨fun ⟨x, hx, he⟩ ↦ he ▸ hx, fun h ↦ ⟨a, h, rfl⟩⟩

theorem image_comp {A : Type u} {B : Type v} {C : Type w} (f : A → B) (g : B → C) :
    image (fun x ↦ g (f x)) = (fun S ↦ image g (image f S)) := by
  apply funext; intro S; apply funext; intro a; apply propext
  constructor
  · intro ⟨x, hx, he⟩
    exact ⟨f x, ⟨x, hx, rfl⟩, he⟩
  · intro ⟨y, ⟨x, hx, he⟩, hy⟩
    exact ⟨x, hx, (congrArg g he).trans hy⟩

theorem image_faithful {A : Type u} {B : Type v} {f g : A → B} (h : image f = image g) :
    f = g := by
  apply funext
  intro a
  have he := congrArg (fun F ↦ F (fun x ↦ x = a) (f a)) h
  have hg : image g (fun x ↦ x = a) (f a) := Eq.mp he ⟨a, rfl, rfl⟩
  obtain ⟨x, hx, he⟩ := hg
  subst x
  exact he.symm

def lift (a : PointInfo M N) : Info (power M) (power N) where
  obj := image a.obj
  attr := image a.attr
  law S T := by
    constructor
    · intro h _ ⟨x, hx, he⟩ t ht
      exact he ▸ (a.law x t).mp (h x hx (a.attr t) ⟨t, ht, rfl⟩)
    · intro h x hx _ ⟨t, ht, he⟩
      exact he ▸ (a.law x t).mpr (h (a.obj x) ⟨x, hx, rfl⟩ t ht)

theorem lift_id (M : X → U → Prop) : (id M).lift = Info.id (power M) :=
  Info.ext image_id image_id

theorem lift_comp (b : PointInfo N L) (a : PointInfo M N) :
    (comp b a).lift = Info.comp b.lift a.lift :=
  Info.ext (image_comp a.obj b.obj) (image_comp b.attr a.attr)

theorem lift_faithful {a b : PointInfo M N} (h : a.lift = b.lift) : a = b :=
  ext (image_faithful (congrArg Info.obj h)) (image_faithful (congrArg Info.attr h))

end PointInfo
end BondChecks

namespace BondChecks
open CharacterizationsChecks Lean.Order Lean.Order.PartialOrder
open scoped Std.Internal.Order
universe a b c d
variable {X : Type a} {U : Type b} {Y : Type c} {V : Type d}

/-- Double derivation is exactly the power context's attribute closure. -/
theorem raw_d (M : X → U → Prop) (T : U → Prop) :
    (power M).d T = up M (down M T) := by
  change (power M).F ((power M).G T) = _
  rw [power_G, power_F]

/-- Double derivation is exactly the power context's object closure. -/
theorem raw_c (M : X → U → Prop) (S : X → Prop) :
    (power M).c S = down M (up M S) := by
  change (power M).G ((power M).F S) = _
  rw [power_F, power_G]

theorem raw_row_closed (M : X → U → Prop) (a : X) : (power M).d (M a) = M a := by
  have he : M a = (power M).F (fun x ↦ x = a) := by
    rw [power_F]
    exact funext (fun t ↦ propext ⟨fun h x hx ↦ hx ▸ h, fun h ↦ h a rfl⟩)
  rw [he]
  exact (power M).FGF _

theorem raw_column_closed (M : X → U → Prop) (t : U) :
    (power M).c (fun a ↦ M a t) = (fun a ↦ M a t) := by
  have he : (fun a ↦ M a t) = (power M).G (fun u ↦ u = t) := by
    rw [power_G]
    exact funext (fun a ↦ propext ⟨fun h u hu ↦ hu ▸ h, fun h ↦ h t rfl⟩)
  rw [he]
  exact (power M).GFG _

/-- The classical comparison is valid for arbitrary point sets. -/
noncomputable def classicalLambda (M : X → U → Prop) : ClassicalBond M (power M).incidence where
  rel a T := ∀ t, T t → M a t
  row_closed a := by
    apply funext; intro T; apply propext
    rw [power_d]
    change T ⊑ (power M).d (Sup (fun B ↦ B ⊑ M a)) ↔ T ⊑ M a
    rw [sup_principal, raw_row_closed]
  col_closed T := by
    change (power M).c (down M T) = down M T
    rw [← power_G]
    exact (power M).GFG _

noncomputable def classicalRho (M : X → U → Prop) : ClassicalBond (power M).incidence M where
  rel S t := ∀ a, S a → M a t
  row_closed S := by
    change (power M).d (up M S) = up M S
    rw [← power_F]
    exact (power M).FGF _
  col_closed t := by
    apply funext; intro S; apply propext
    rw [power_c]
    change S ⊑ (power M).c (Sup (fun B ↦ B ⊑ (fun a ↦ M a t))) ↔ S ⊑ (fun a ↦ M a t)
    rw [sup_principal, raw_column_closed]

theorem classical_rho_lambda (M : X → U → Prop) :
    ClassicalBond.comp (classicalRho M) (classicalLambda M) = ClassicalBond.id M := by
  apply ClassicalBond.ext
  intro a t
  rw [ClassicalBond.comp_incidence, ClassicalBond.id_incidence]
  constructor
  · intro h
    exact h (fun x ↦ x = a) (fun T hT x hx u hu ↦ hx ▸ hT u hu) a rfl
  · intro h S hS x hx
    exact hS (fun u ↦ u = t) (fun u hu ↦ hu ▸ h) x hx t rfl

theorem classical_lambda_rho (M : X → U → Prop) :
    ClassicalBond.comp (classicalLambda M) (classicalRho M) =
      ClassicalBond.id (power M).incidence := by
  apply ClassicalBond.ext
  intro S T
  rw [ClassicalBond.comp_incidence, ClassicalBond.id_incidence]
  constructor
  · intro h a ha t ht
    exact h a (fun u hu ↦ hu a ha) t ht
  · intro h a ha t ht
    exact ha t (fun x hx ↦ h x hx t ht)

/-- Forgetting lattice operations preserves the same bond relation. -/
noncomputable def underlyingBond {A : Type a} {B : Type b} {C : Type c} {D : Type d}
    [CompleteLattice A] [CompleteLattice B]
    [CompleteLattice C] [CompleteLattice D] {I : Context A B} {J : Context C D}
    (R : Bond I J) : ClassicalBond I.incidence J.incidence where
  rel := R.rel.incidence
  row_closed a := by
    rw [raw_d]
    exact funext (fun t ↦ propext (bond_classical_rows R a t))
  col_closed t := by
    rw [raw_c]
    exact funext (fun a ↦ propext (bond_classical_columns R a t))

theorem classical_lambda_natural {M : X → U → Prop} {N : Y → V → Prop}
    (R : ClassicalBond M N) :
    ClassicalBond.comp (ClassicalBond.recover R.lift.rectangle) (classicalLambda M) =
      ClassicalBond.comp (classicalLambda N) R := by
  apply ClassicalBond.ext
  intro a T
  rw [ClassicalBond.comp_incidence, ClassicalBond.comp_incidence]
  have point : (∀ y, down N (R.rel a) y → ∀ v, T v → N y v) ↔ ∀ v, T v → R.rel a v := by
    have hc := R.row_closed a
    rw [raw_d] at hc
    constructor
    · intro h v hv
      have hv' : up N (down N (R.rel a)) v := fun y hy ↦ h y hy v hv
      exact Eq.mp (congrArg (fun S ↦ S v) hc) hv'
    · intro h y hy v hv
      exact hy v (h v hv)
  change (∀ S, down (power M).incidence ((classicalLambda M).rel a) S →
    (ClassicalBond.recover R.lift.rectangle).rel S T) ↔
      (∀ b, down N (R.rel a) b → ∀ v, T v → N b v)
  rw [point]
  have recover_rect (S : X → Prop) :
      (ClassicalBond.recover R.lift.rectangle).rel S T ↔
        ∀ x, S x → ∀ t, T t → R.rel x t := by
    exact R.lift.rectangle_singleton S T
  constructor
  · intro h v hv
    have hs := h (fun x ↦ x = a) (fun B hB x hx u hu ↦ hx ▸ hB u hu)
    exact (recover_rect _).mp hs a rfl v hv
  · intro h S hS
    apply (recover_rect S).mpr
    intro x hx v hv
    have hc := R.col_closed v
    rw [raw_c] at hc
    have hb : down M (up M (fun b ↦ R.rel b v)) x := by
      intro u hu
      have hau := hu a (h v hv)
      exact hS (fun t ↦ t = u) (fun t ht ↦ ht ▸ hau) x hx u rfl
    exact Eq.mp (congrArg (fun B ↦ B x) hc) hb

end BondChecks

namespace BondChecks
open CharacterizationsChecks Lean.Order
open scoped Std.Internal.Order
universe a b c d

/-- Theorem 3.4, including both implications for the prescribed rectangle relation. -/
theorem classical_bond_iff {X : Type a} {U : Type b} {Y : Type c} {V : Type d}
    (M : X → U → Prop) (N : Y → V → Prop) (R : X → V → Prop) :
    ((∀ x, (power N).d (R x) = R x) ∧
      ∀ t, (power M).c (fun x ↦ R x t) = (fun x ↦ R x t)) ↔
        ∃ Q : Bond (power M) (power N), Q.rel = power R := by
  constructor
  · intro ⟨hr, hc⟩
    exact ⟨(ClassicalBond.mk R hr hc).lift, rfl⟩
  · intro ⟨Q, hQ⟩
    have he : (ClassicalBond.recover Q).rel = R := by
      apply funext; intro x; apply funext; intro t; apply propext
      change Q.rel.incidence (fun a ↦ a = x) (fun v ↦ v = t) ↔ R x t
      rw [hQ]
      exact ⟨fun h ↦ h x rfl t rfl, fun h _ hx _ ht ↦ hx ▸ ht ▸ h⟩
    have hr := (ClassicalBond.recover Q).row_closed
    have hc := (ClassicalBond.recover Q).col_closed
    rw [he] at hr hc
    exact ⟨hr, hc⟩

end BondChecks

namespace BondChecks
open CharacterizationsChecks Lean.Order Lean.Order.PartialOrder
open scoped Std.Internal.Order
universe a b

/--
The consequence in Lemma 5.1: every classical closed extent is principal with closed generator.
-/
theorem closed_extent_iff_principal {X : Type a} {U : Type b}
    [CompleteLattice X] [CompleteLattice U] (I : Context X U) (S : X → Prop) :
    (power I.incidence).c S = S ↔ ∃ A, I.c A = A ∧ S = (fun x ↦ x ⊑ A) := by
  constructor
  · intro h
    refine ⟨I.c (Sup S), I.c_closure.idem _, ?_⟩
    apply funext; intro x; apply propext
    exact (congrArg (fun T ↦ T x) h).to_iff.symm.trans (power_c I S x)
  · intro ⟨A, hA, hS⟩
    subst S
    apply funext; intro x; apply propext
    rw [power_c, sup_principal, hA]

theorem closed_intent_iff_principal {X : Type a} {U : Type b}
    [CompleteLattice X] [CompleteLattice U] (I : Context X U) (T : U → Prop) :
    (power I.incidence).d T = T ↔ ∃ u, I.d u = u ∧ T = (fun t ↦ t ⊑ u) := by
  constructor
  · intro h
    refine ⟨I.d (Sup T), I.d_closure.idem _, ?_⟩
    apply funext; intro t; apply propext
    exact (congrArg (fun S ↦ S t) h).to_iff.symm.trans (power_d I T t)
  · intro ⟨u, hu, hT⟩
    subst T
    apply funext; intro t; apply propext
    rw [power_d, sup_principal, hu]

end BondChecks
