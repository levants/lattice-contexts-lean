module

public import BondChecksSubcontexts

/-!
# Kernel characterization of monic bonds

The equal-composite calculation is proved by the manuscript's two inequalities.
Necessity uses its two-element order context and the explicit bonds with a full
bottom row and prescribed closed top row. Sufficiency cancels row generators.
All categorical statements use Mathlib `Mono` in the existing bond category.
-/

@[expose] public section

universe u v w x y z

namespace BondChecks.Monics
open CharacterizationsChecks Lean.Order Lean.Order.PartialOrder
open Lean.Order.CompleteLattice CategoryTheory BondChecks.Categorical

/-- Extensionality through principal row generators. -/
theorem row_ext {X : Type u} {U : Type v} {Y : Type w} {V : Type x}
    [Lean.Order.CompleteLattice X] [Lean.Order.CompleteLattice U]
    [Lean.Order.CompleteLattice Y] [Lean.Order.CompleteLattice V]
    {I : Context X U} {J : Context Y V} (R Q : Bond I J)
    (h : ∀ a, R.rel.F a = Q.rel.F a) : R = Q := by
  apply Bond.ext
  intro a t
  rw [R.rel.incidence_iff_le_F, Q.rel.incidence_iff_le_F, h a]

section
variable {X : Type u} {U : Type v} {Y : Type w} {V : Type x}
variable {Z : Type y} {W : Type z}
variable [Lean.Order.CompleteLattice X] [Lean.Order.CompleteLattice U]
variable [Lean.Order.CompleteLattice Y] [Lean.Order.CompleteLattice V]
variable [Lean.Order.CompleteLattice Z] [Lean.Order.CompleteLattice W]
variable {I : Context X U} {J : Context Y V} {K : Context Z W}

/-- The first of the manuscript's two incidence chains. -/
theorem equal_composites_row_le (R : Bond I J) (Q₁ Q₂ : Bond K I)
    (h : Bond.comp R Q₁ = Bond.comp R Q₂) (a : Z) :
    R.rel.F (I.G (Q₁.rel.F a)) ⊑ R.rel.F (I.G (Q₂.rel.F a)) := by
  have hm := (R.rel.incidence_iff_le_F (I.G (Q₁.rel.F a)) _).mpr rel_refl
  have hc := (Bond.comp_incidence R Q₁ a _).mpr hm
  rw [h] at hc
  exact (R.rel.incidence_iff_le_F _ _).mp ((Bond.comp_incidence R Q₂ a _).mp hc)

/-- Equality follows by repeating the same incidence argument in the reverse direction. -/
theorem equal_composites_row_generators (R : Bond I J) (Q₁ Q₂ : Bond K I)
    (h : Bond.comp R Q₁ = Bond.comp R Q₂) (a : Z) :
    R.rel.F (I.G (Q₁.rel.F a)) = R.rel.F (I.G (Q₂.rel.F a)) :=
  rel_antisymm (equal_composites_row_le R Q₁ Q₂ h a)
    (equal_composites_row_le R Q₂ Q₁ h.symm a)

/-- This implication holds for every bond, without a monicity assumption. -/
theorem source_generator_eq (R : Bond I J) {a b : X} (h : I.F a = I.F b) :
    R.rel.F a = R.rel.F b :=
  (R.F_absorb a).symm.trans ((congrArg R.rel.F (congrArg I.G h)).trans (R.F_absorb b))

/-- Equality of kernels as relations on the common domain. -/
def SameKernel {A : Type u} {B : Type v} {C : Type w} (f : A → B) (g : A → C) : Prop :=
  ∀ a b, f a = f b ↔ g a = g b

/-- The kernel relation is a subset of the product of the domain with itself. -/
def kernelRelation {A : Type u} {B : Type v} (f : A → B) : A × A → Prop :=
  fun p ↦ f p.1 = f p.2

theorem sameKernel_iff_relation_eq {A : Type u} {B : Type v} {C : Type w}
    (f : A → B) (g : A → C) : SameKernel f g ↔ kernelRelation f = kernelRelation g := by
  constructor
  · intro h
    exact funext (fun p ↦ propext (h p.1 p.2))
  · intro h a b
    exact (congrFun h (a, b)).to_iff

/-- The sufficient direction, with arbitrary raw source and target carrier universes. -/
theorem kernel_cancel (R : Bond I J) (h : SameKernel R.rel.F I.F)
    (Q₁ Q₂ : Bond K I) (hc : Bond.comp R Q₁ = Bond.comp R Q₂) : Q₁ = Q₂ := by
  apply row_ext Q₁ Q₂
  intro a
  have he := (h _ _).mp (equal_composites_row_generators R Q₁ Q₂ hc a)
  change I.d (Q₁.rel.F a) = I.d (Q₂.rel.F a) at he
  rw [Q₁.row_closed, Q₂.row_closed] at he
  exact he

/-- Incidence contains the empty object join in every column. -/
theorem incidence_bottom (I : Context X U) (t : U) :
    I.incidence (Sup (fun _ : X ↦ False)) t := I.join_left _ t (fun _ h ↦ h.elim)

/-- Thus the bottom row generator is the top attribute, with no nonempty restriction. -/
theorem F_bottom (I : Context X U) :
    I.F (Sup (fun _ : X ↦ False)) = Sup (fun _ : U ↦ True) :=
  sup_congr (fun t ↦ ⟨fun _ ↦ trivial, fun _ ↦ incidence_bottom I t⟩)

end

/-- The two-element probe, available in the universe of the bundled context category. -/
inductive Two : Type u where
  | bot | top

namespace Two

def le : Two.{u} → Two.{u} → Prop := fun a b ↦ a = bot ∨ b = top

instance : Lean.Order.PartialOrder Two.{u} where
  rel := le
  rel_refl := by intro a; cases a <;> simp [le]
  rel_trans := by intro a b c; cases a <;> cases b <;> cases c <;> simp_all [le]
  rel_antisymm := by intro a b; cases a <;> cases b <;> simp_all [le]

theorem bot_le (a : Two.{u}) : bot ⊑ a := Or.inl rfl
theorem le_top (a : Two.{u}) : a ⊑ top := Or.inr rfl

noncomputable def joinSet (S : Two.{u} → Prop) : Two.{u} := by
  classical
  exact if S top then top else bot

theorem joinSet_spec (S : Two.{u} → Prop) : is_sup S (joinSet S) := by
  classical
  intro b
  by_cases h : S top
  · simp only [joinSet, ite_eq_left h]
    constructor
    · intro hb a ha
      cases a
      · exact bot_le b
      · exact hb
    · intro hb
      exact hb top h
  · simp only [joinSet, ite_eq_right h]
    constructor
    · intro _ a ha
      cases a
      · exact bot_le b
      · exact (h ha).elim
    · intro _
      exact bot_le b

noncomputable instance lattice : Lean.Order.CompleteLattice Two.{u} where
  toPartialOrder := inferInstance
  has_sup S := ⟨joinSet S, joinSet_spec S⟩

end Two

/-- The canonical context `(2, 2ᵒᵖ, ≤)` from the manuscript. -/
noncomputable def probeSup : Revision.SupObject.{u} := ⟨Two.{u}, inferInstance⟩

noncomputable def probeContext : Context Two.{u} (Reversed probeSup.{u}) :=
  orderConcept probeSup

theorem probe_context_F (a : Two.{u}) : probeContext.F a = ⟨a⟩ := by
  exact Context.ofGalois_F (fun q : Two.{u} ↦ (⟨q⟩ : Reversed probeSup))
    Reversed.val (fun _ _ ↦ Iff.rfl) a

theorem probe_context_G (t : Reversed probeSup.{u}) : probeContext.G t = t.val := by
  exact Context.ofGalois_G (fun q : Two.{u} ↦ (⟨q⟩ : Reversed probeSup))
    Reversed.val (fun _ _ ↦ Iff.rfl) t

theorem probe_c (a : Two.{u}) : probeContext.c a = a := orderConcept_c probeSup a

theorem probe_d (t : Reversed probeSup.{u}) : probeContext.d t = t :=
  orderConcept_d probeSup t

section
variable {X : Type u} {U : Type v}
variable [Lean.Order.CompleteLattice X] [Lean.Order.CompleteLattice U]

/-- The prescribed top row and full bottom row of the probe bond. -/
noncomputable def probeF (I : Context X U) (a : X) : Two.{u} → U
  | .bot => I.F (Sup (fun _ : X ↦ False))
  | .top => I.F a

/-- The two principal columns of the probe relation. -/
noncomputable def probeG (I : Context X U) (a : X) (t : U) : Two.{u} := by
  classical
  exact if t ⊑ I.F a then .top else .bot

theorem probe_galois (I : Context X U) (a : X) (q : Two.{u}) (t : U) :
    t ⊑ probeF I a q ↔ q ⊑ probeG I a t := by
  classical
  cases q
  · exact ⟨fun _ ↦ Two.bot_le _,
      fun _ ↦ (I.incidence_iff_le_F _ t).mp (incidence_bottom I t)⟩
  · by_cases h : t ⊑ I.F a
    · simp [probeF, probeG, h, PartialOrder.rel, Two.le]
    · simp [probeF, probeG, h, PartialOrder.rel, Two.le]

/-- Derives the Galois ideal, both arbitrary-join conditions, and both bond closures.
The source closure is identity; target rows are in the image of `I.F`. -/
noncomputable def probeBond (I : Context X U) (a : X) : Bond probeContext.{u} I :=
  Bond.ofGalois (probeF I a) (probeG I a) (probe_galois I a)
    (fun q ↦ by cases q <;> exact I.FGF _) (fun t ↦ probe_c _)

theorem probe_F (I : Context X U) (a : X) (q : Two.{u}) :
    (probeBond I a).rel.F q = probeF I a q := Bond.ofGalois_F ..

theorem probe_G (I : Context X U) (a : X) (t : U) :
    (probeBond I a).rel.G t = probeG I a t := Bond.ofGalois_G ..

/-- Literal equality with the union of the two rows displayed in the manuscript. -/
theorem probe_incidence (I : Context X U) (a : X) (q : Two.{u}) (t : U) :
    (probeBond I a).rel.incidence q t ↔ q = .bot ∨ (q = .top ∧ t ⊑ I.F a) := by
  rw [(probeBond I a).rel.incidence_iff_le_F, probe_F]
  cases q
  · exact ⟨fun _ ↦ Or.inl rfl,
      fun _ ↦ (I.incidence_iff_le_F _ t).mp (incidence_bottom I t)⟩
  · simp [probeF]

theorem probe_eq_iff (I : Context X U) (a b : X) :
    probeBond I a = probeBond I b ↔ I.F a = I.F b := by
  constructor
  · intro h
    have he := congrArg (fun Q ↦ Q.rel.F Two.top) h
    rw [probe_F, probe_F] at he
    exact he
  · intro h
    apply row_ext
    intro q
    rw [probe_F, probe_F]
    cases q
    · rfl
    · exact h

end

section
variable {X U Y V : Type u}
variable [Lean.Order.CompleteLattice X] [Lean.Order.CompleteLattice U]
variable [Lean.Order.CompleteLattice Y] [Lean.Order.CompleteLattice V]
variable {I : Context X U} {J : Context Y V}

theorem probe_comp_top (R : Bond I J) (a : X) :
    (Bond.comp R (probeBond I a)).rel.F Two.top = R.rel.F a := by
  rw [Bond.comp_F, probe_F]
  exact R.F_absorb a

theorem probe_comp_bottom (R : Bond I J) (a : X) :
    (Bond.comp R (probeBond I a)).rel.F Two.bot = Sup (fun _ : V ↦ True) := by
  rw [Bond.comp_F, probe_F]
  change R.rel.F (I.c (Sup (fun _ : X ↦ False))) = _
  rw [R.F_absorb]
  exact F_bottom R.rel

/-- Equal original row generators give equal probe composites at both probe points. -/
theorem probe_composites_eq (R : Bond I J) {a b : X} (h : R.rel.F a = R.rel.F b) :
    Bond.comp R (probeBond I a) = Bond.comp R (probeBond I b) := by
  apply row_ext
  intro q
  cases q
  · rw [probe_comp_bottom, probe_comp_bottom]
  · rw [probe_comp_top, probe_comp_top, h]

/-- Monicity gives the nontrivial kernel implication by cancelling the two probe bonds. -/
theorem monic_kernel_necessity (R : Bond I J)
    (hm : @Mono LatticeContext.{u} _ (ofContext I) (ofContext J) R) :
    SameKernel R.rel.F I.F := by
  intro a b
  constructor
  · intro h
    have hc := probe_composites_eq R h
    have hq := hm.right_cancellation (Z := ofContext probeContext.{u})
      (probeBond I a) (probeBond I b) hc
    exact (probe_eq_iff I a b).mp hq
  · exact source_generator_eq R

/-- Kernel equality supplies categorical cancellation for every incoming bond. -/
theorem monic_kernel_sufficiency (R : Bond I J) (h : SameKernel R.rel.F I.F) :
    @Mono LatticeContext.{u} _ (ofContext I) (ofContext J) R where
  right_cancellation Q₁ Q₂ hc := kernel_cancel R h Q₁ Q₂ hc

/-- The full iff statement, with exactly the manuscript's pointwise kernel condition. -/
theorem monic_iff_same_kernel (R : Bond I J) :
    @Mono LatticeContext.{u} _ (ofContext I) (ofContext J) R ↔
      SameKernel R.rel.F I.F :=
  ⟨monic_kernel_necessity R, monic_kernel_sufficiency R⟩

/-- The separate sufficient lemma uses literal equality of the two kernel relations. -/
theorem monic_of_kernel_relation_eq (R : Bond I J)
    (h : kernelRelation R.rel.F = kernelRelation I.F) :
    @Mono LatticeContext.{u} _ (ofContext I) (ofContext J) R :=
  monic_kernel_sufficiency R ((sameKernel_iff_relation_eq _ _).mpr h)

end
end BondChecks.Monics
