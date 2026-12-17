module

public import CharacterizationsChecks.Context

/-!
# Bond calculus on arbitrary complete lattices

The order and context modules are copied from the companion's checked source.
`⊑` is the manuscript's `≤`. Bonds contain exactly a Galois ideal and its two
closed-generator conditions. No monotonicity is assumed for infomorphisms.
-/

@[expose] public section

universe u v w x y z p q

namespace BondChecks
open CharacterizationsChecks Lean.Order Lean.Order.PartialOrder
open Lean.Order.CompleteLattice

variable {X : Type u} {U : Type v} {Y : Type w} {V : Type x}
variable {Z : Type y} {W : Type z} {T : Type p} {H : Type q}
variable [CompleteLattice X] [CompleteLattice U] [CompleteLattice Y] [CompleteLattice V]
variable [CompleteLattice Z] [CompleteLattice W] [CompleteLattice T] [CompleteLattice H]

/-- The bond axioms, with arbitrary joins already encoded by `Context`. -/
structure Bond (I : Context X U) (J : Context Y V) where
  rel : Context X V
  row_closed : ∀ a, J.d (rel.F a) = rel.F a
  col_closed : ∀ t, I.c (rel.G t) = rel.G t

namespace Bond
variable {I : Context X U} {J : Context Y V} {K : Context Z W} {L : Context T H}

theorem ext {R Q : Bond I J} (h : ∀ a t, R.rel.incidence a t ↔ Q.rel.incidence a t) :
    R = Q := by
  have he : R.rel.incidence = Q.rel.incidence :=
    funext (fun a ↦ funext (fun t ↦ propext (h a t)))
  cases R with | mk r hr hc =>
    cases Q with | mk s hs hd =>
      cases r
      cases s
      cases he
      rfl

theorem absorb_left (R : Bond I J) (a : X) (t : V) :
    R.rel.incidence (I.c a) t ↔ R.rel.incidence a t := by
  rw [R.rel.incidence_iff_le_G, R.rel.incidence_iff_le_G]
  exact I.c_closure.le_closed_iff (R.col_closed t)

theorem absorb_right (R : Bond I J) (a : X) (t : V) :
    R.rel.incidence a (J.d t) ↔ R.rel.incidence a t := by
  rw [R.rel.incidence_iff_le_F, R.rel.incidence_iff_le_F]
  exact J.d_closure.le_closed_iff (R.row_closed a)

theorem F_absorb (R : Bond I J) (a : X) : R.rel.F (I.c a) = R.rel.F a :=
  sup_congr (R.absorb_left a)

theorem G_absorb (R : Bond I J) (t : V) : R.rel.G (J.d t) = R.rel.G t :=
  sup_congr (fun a ↦ R.absorb_right a t)

/-- The two equivalent comparisons in Proposition 4.2. -/
theorem middle_iff (R : Bond I J) (Q : Bond J K) (a : X) (t : W) :
    J.G (R.rel.F a) ⊑ Q.rel.G t ↔ J.F (Q.rel.G t) ⊑ R.rel.F a := by
  constructor
  · intro h
    have he := J.F_antitone h
    change J.F (Q.rel.G t) ⊑ J.d (R.rel.F a) at he
    rw [R.row_closed] at he
    exact he
  · intro h
    have he := J.G_antitone h
    change J.G (R.rel.F a) ⊑ J.c (Q.rel.G t) at he
    rw [Q.col_closed] at he
    exact he

/-- Derives a Galois ideal from the antitone adjunction, including empty joins. -/
def ofGalois (F : X → V) (G : V → X) (h : ∀ a t, t ⊑ F a ↔ a ⊑ G t)
    (hr : ∀ a, J.d (F a) = F a) (hc : ∀ t, I.c (G t) = G t) : Bond I J where
  rel := {
    incidence := fun a t ↦ a ⊑ G t
    lower_left := fun hab hb ↦ rel_trans hab hb
    lower_right := fun {a} {s} {t} hst ha ↦ (h a s).mp (rel_trans hst ((h a t).mpr ha))
    join_left := fun S _ hs ↦ sup_le S hs
    join_right := fun a S hs ↦ (h a (Sup S)).mp
      (sup_le S (fun t ht ↦ (h a t).mpr (hs t ht))) }
  row_closed a := by
    have he : Sup (fun t ↦ a ⊑ G t) = F a :=
      (sup_congr (fun t ↦ (h a t).symm)).trans (sup_principal (F a))
    change J.d (Sup (fun t ↦ a ⊑ G t)) = Sup (fun t ↦ a ⊑ G t)
    rw [he]
    exact hr a
  col_closed t := by
    change I.c (Sup (fun a ↦ a ⊑ G t)) = Sup (fun a ↦ a ⊑ G t)
    rw [sup_principal]
    exact hc t

theorem ofGalois_F (F : X → V) (G : V → X) (h : ∀ a t, t ⊑ F a ↔ a ⊑ G t)
    (hr : ∀ a, J.d (F a) = F a) (hc : ∀ t, I.c (G t) = G t) (a : X) :
    (ofGalois F G h hr hc).rel.F a = F a :=
  (sup_congr (fun t ↦ (h a t).symm)).trans (sup_principal (F a))

theorem ofGalois_G (F : X → V) (G : V → X) (h : ∀ a t, t ⊑ F a ↔ a ⊑ G t)
    (hr : ∀ a, J.d (F a) = F a) (hc : ∀ t, I.c (G t) = G t) (t : V) :
    (ofGalois F G h hr hc).rel.G t = G t := sup_principal (G t)

noncomputable def comp (Q : Bond J K) (R : Bond I J) : Bond I K :=
  ofGalois (fun a ↦ Q.rel.F (J.G (R.rel.F a)))
    (fun t ↦ R.rel.G (J.F (Q.rel.G t)))
    (fun a t ↦ (Q.rel.incidence_iff_le_F _ _).symm.trans
      ((Q.rel.incidence_iff_le_G _ _).trans
        ((middle_iff R Q a t).trans
          ((R.rel.incidence_iff_le_F _ _).symm.trans (R.rel.incidence_iff_le_G _ _)))))
    (fun _ ↦ Q.row_closed _) (fun _ ↦ R.col_closed _)

theorem comp_F (Q : Bond J K) (R : Bond I J) (a : X) :
    (comp Q R).rel.F a = Q.rel.F (J.G (R.rel.F a)) := ofGalois_F ..

theorem comp_G (Q : Bond J K) (R : Bond I J) (t : W) :
    (comp Q R).rel.G t = R.rel.G (J.F (Q.rel.G t)) := ofGalois_G ..

theorem comp_incidence (Q : Bond J K) (R : Bond I J) (a : X) (t : W) :
    (comp Q R).rel.incidence a t ↔ Q.rel.incidence (J.G (R.rel.F a)) t := by
  rw [(comp Q R).rel.incidence_iff_le_F, comp_F, Q.rel.incidence_iff_le_F]

def id (I : Context X U) : Bond I I := ⟨I, I.FGF, I.GFG⟩

theorem id_comp (R : Bond I J) : comp (id J) R = R := by
  apply ext
  intro a t
  rw [(comp (id J) R).rel.incidence_iff_le_F, comp_F]
  change t ⊑ J.d (R.rel.F a) ↔ R.rel.incidence a t
  rw [R.row_closed, R.rel.incidence_iff_le_F]

theorem comp_id (R : Bond I J) : comp R (id I) = R := by
  apply ext
  intro a t
  rw [comp_incidence]
  exact R.absorb_left a t

theorem assoc (R : Bond I J) (Q : Bond J K) (S : Bond K L) :
    comp S (comp Q R) = comp (comp S Q) R := by
  apply ext
  intro a t
  rw [comp_incidence, comp_F, comp_incidence, comp_incidence]

/-- Converse exchanges the source/target closures. -/
def transpose (R : Bond I J) : Bond J.transpose I.transpose where
  rel := R.rel.transpose
  row_closed := R.col_closed
  col_closed := R.row_closed

theorem transpose_twice (R : Bond I J) : R.transpose.transpose = R := rfl

theorem transpose_comp (Q : Bond J K) (R : Bond I J) :
    (comp Q R).transpose = comp R.transpose Q.transpose := by
  apply ext
  intro t a
  change (comp Q R).rel.incidence a t ↔ (comp R.transpose Q.transpose).rel.incidence t a
  rw [(comp Q R).rel.incidence_iff_le_G, comp_G, comp_incidence]
  exact (R.rel.incidence_iff_le_G a (J.F (Q.rel.G t))).symm

end Bond
end BondChecks

namespace BondChecks
open CharacterizationsChecks Lean.Order Lean.Order.PartialOrder
open Lean.Order.CompleteLattice

variable {X : Type u} {U : Type v} {Y : Type w} {V : Type x}
variable {Z : Type y} {W : Type z}
variable [CompleteLattice X] [CompleteLattice U] [CompleteLattice Y] [CompleteLattice V]
variable [CompleteLattice Z] [CompleteLattice W]

/-- Arbitrary component functions satisfying exactly the incidence law. -/
structure Info (I : Context X U) (J : Context Y V) where
  obj : X → Y
  attr : V → U
  law : IsInfomorphism I J obj attr

namespace Info
variable {I : Context X U} {J : Context Y V} {K : Context Z W}

theorem ext {a b : Info I J} (hf : a.obj = b.obj) (hg : a.attr = b.attr) : a = b := by
  cases a
  cases b
  cases hf
  cases hg
  rfl

def id (I : Context X U) : Info I I := ⟨fun a ↦ a, fun t ↦ t, fun _ _ ↦ Iff.rfl⟩

def comp (b : Info J K) (a : Info I J) : Info I K :=
  ⟨fun x ↦ b.obj (a.obj x), fun t ↦ a.attr (b.attr t),
    fun x t ↦ (a.law x (b.attr t)).trans (b.law (a.obj x) t)⟩

noncomputable def induced (a : Info I J) : Bond I J :=
  Bond.ofGalois (fun x ↦ J.F (a.obj x)) (fun t ↦ I.G (a.attr t))
    (fun x t ↦ (J.incidence_iff_le_F _ _).symm.trans
      ((a.law x t).symm.trans (I.incidence_iff_le_G _ _)))
    (fun x ↦ J.FGF (a.obj x)) (fun t ↦ I.GFG (a.attr t))

theorem induced_incidence (a : Info I J) (x : X) (t : V) :
    a.induced.rel.incidence x t ↔ J.incidence (a.obj x) t := by
  change x ⊑ I.G (a.attr t) ↔ J.incidence (a.obj x) t
  exact (I.incidence_iff_le_G x (a.attr t)).symm.trans (a.law x t)

theorem induced_F (a : Info I J) (x : X) : a.induced.rel.F x = J.F (a.obj x) :=
  Bond.ofGalois_F ..

theorem induced_G (a : Info I J) (t : V) : a.induced.rel.G t = I.G (a.attr t) :=
  Bond.ofGalois_G ..

theorem induced_id (I : Context X U) : (id I).induced = Bond.id I := by
  apply Bond.ext
  intro x t
  exact induced_incidence (id I) x t

theorem induced_comp (b : Info J K) (a : Info I J) :
    (comp b a).induced = Bond.comp b.induced a.induced := by
  apply Bond.ext
  intro x t
  rw [induced_incidence, Bond.comp_incidence, induced_F, induced_incidence]
  change K.incidence (b.obj (a.obj x)) t ↔ K.incidence (b.obj (J.c (a.obj x))) t
  exact ((b.law (a.obj x) t).symm.trans
    ((J.close_left (a.obj x) (b.attr t)).symm.trans (b.law (J.c (a.obj x)) t)))

/-- Closing the two output values preserves incidence, without monotonicity. -/
noncomputable def normalize (a : Info I J) : Info I J where
  obj x := J.c (a.obj x)
  attr t := I.d (a.attr t)
  law x t := (I.close_right x (a.attr t)).trans
    ((a.law x t).trans (J.close_left (a.obj x) t).symm)

def Normalized (a : Info I J) : Prop :=
  (∀ x, J.c (a.obj x) = a.obj x) ∧ (∀ t, I.d (a.attr t) = a.attr t)

theorem normalize_normalized (a : Info I J) : a.normalize.Normalized :=
  ⟨fun _ ↦ J.c_closure.idem _, fun _ ↦ I.d_closure.idem _⟩

theorem normalized_iff (a : Info I J) : a.Normalized ↔ a.normalize = a := by
  constructor
  · intro ⟨hf, hg⟩
    exact ext (funext hf) (funext hg)
  · intro h
    exact ⟨fun x ↦ congrArg (fun b ↦ b.obj x) h,
      fun t ↦ congrArg (fun b ↦ b.attr t) h⟩

theorem normalize_idempotent (a : Info I J) : a.normalize.normalize = a.normalize :=
  (normalized_iff _).mp (normalize_normalized a)

theorem normalized_comp {a : Info I J} {b : Info J K}
    (ha : a.Normalized) (hb : b.Normalized) : (comp b a).Normalized :=
  ⟨fun _ ↦ hb.1 _, fun _ ↦ ha.2 _⟩

theorem normalized_input (a : Info I J) :
    (∀ x, a.normalize.obj (I.c x) = a.normalize.obj x) ∧
      (∀ t, a.normalize.attr (J.d t) = a.normalize.attr t) :=
  ⟨normalized_invariant a.law,
    normalized_invariant ((transpose_infomorphism I J a.obj a.attr).mp a.law)⟩

theorem normalized_identity_left {a : Info I J} (ha : a.Normalized) :
    comp (id J).normalize a = a := by
  apply ext
  · exact funext ha.1
  · apply funext
    intro t
    have h := normalized_invariant ((transpose_infomorphism I J a.obj a.attr).mp a.law) t
    change I.d (a.attr (J.d t)) = I.d (a.attr t) at h
    rw [ha.2, ha.2] at h
    exact h

theorem normalized_identity_right {a : Info I J} (ha : a.Normalized) :
    comp a (id I).normalize = a := by
  apply ext
  · apply funext
    intro x
    have h := normalized_invariant a.law x
    rw [ha.1, ha.1] at h
    exact h
  · exact funext ha.2

/-- Swapping functions gives the transpose infomorphism. -/
def transpose (a : Info I J) : Info J.transpose I.transpose :=
  ⟨a.attr, a.obj, (transpose_infomorphism I J a.obj a.attr).mp a.law⟩

theorem transpose_twice (a : Info I J) : a.transpose.transpose = a := rfl

theorem transpose_comp (b : Info J K) (a : Info I J) :
    (comp b a).transpose = comp a.transpose b.transpose := rfl

end Info

namespace Bond
variable {I : Context X U} {J : Context Y V} {K : Context Z W}

/-- Canonical representative from closed generators; no choice of points. -/
noncomputable def representative (R : Bond I J) : Info I J where
  obj x := J.G (R.rel.F x)
  attr t := I.F (R.rel.G t)
  law x t := by
    rw [I.incidence_iff_le_G, J.incidence_iff_le_F]
    change x ⊑ I.c (R.rel.G t) ↔ t ⊑ J.d (R.rel.F x)
    rw [R.col_closed, R.row_closed]
    exact (R.rel.incidence_iff_le_G x t).symm.trans (R.rel.incidence_iff_le_F x t)

theorem representative_normalized (R : Bond I J) : R.representative.Normalized :=
  ⟨fun _ ↦ J.GFG _, fun _ ↦ I.FGF _⟩

theorem induced_representative (R : Bond I J) : R.representative.induced = R := by
  apply ext
  intro x t
  rw [Info.induced_incidence, J.incidence_iff_le_F]
  change t ⊑ J.d (R.rel.F x) ↔ R.rel.incidence x t
  rw [R.row_closed, R.rel.incidence_iff_le_F]

theorem representative_induced (a : Info I J) : a.induced.representative = a.normalize := by
  apply Info.ext
  · exact funext (fun x ↦ congrArg J.G (a.induced_F x))
  · exact funext (fun t ↦ congrArg I.F (a.induced_G t))

theorem representative_comp (Q : Bond J K) (R : Bond I J) :
    (comp Q R).representative = Info.comp Q.representative R.representative := by
  apply Info.ext
  · exact funext (fun x ↦ congrArg K.G (comp_F Q R x))
  · exact funext (fun t ↦ congrArg I.F (comp_G Q R t))

end Bond

namespace Info
variable {I : Context X U} {J : Context Y V} {K : Context Z W}

theorem induced_eq_iff_normalize_eq (a b : Info I J) :
    a.induced = b.induced ↔ a.normalize = b.normalize := by
  constructor
  · intro h
    have he := congrArg Bond.representative h
    rw [Bond.representative_induced, Bond.representative_induced] at he
    exact he
  · intro h
    have he := congrArg Info.induced h
    have ra := congrArg Info.induced (Bond.representative_induced a)
    have rb := congrArg Info.induced (Bond.representative_induced b)
    rw [Bond.induced_representative] at ra rb
    exact ra.trans (he.trans rb.symm)

theorem induced_injective_on_normalized {a b : Info I J}
    (ha : a.Normalized) (hb : b.Normalized) (h : a.induced = b.induced) : a = b := by
  have he := (induced_eq_iff_normalize_eq a b).mp h
  rw [(normalized_iff a).mp ha, (normalized_iff b).mp hb] at he
  exact he

/-- Kernel congruence, compatible with composition of arbitrary raw pairs. -/
theorem kernel_comp {a a' : Info I J} {b b' : Info J K}
    (ha : a.induced = a'.induced) (hb : b.induced = b'.induced) :
    (comp b a).induced = (comp b' a').induced := by
  rw [induced_comp, induced_comp, ha, hb]

def bondSetoid (I : Context X U) (J : Context Y V) : Setoid (Info I J) where
  r a b := a.induced = b.induced
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h k ↦ h.trans k⟩

abbrev QHom (I : Context X U) (J : Context Y V) := Quotient (bondSetoid I J)

noncomputable def quotientToBond : QHom I J → Bond I J :=
  Quotient.lift Info.induced (fun _ _ h ↦ h)

noncomputable def bondToQuotient (R : Bond I J) : QHom I J :=
  Quotient.mk _ R.representative

theorem quotient_bond_roundtrip (R : Bond I J) : quotientToBond (bondToQuotient R) = R :=
  Bond.induced_representative R

theorem bond_quotient_roundtrip (a : QHom I J) : bondToQuotient (quotientToBond a) = a := by
  refine Quotient.inductionOn a ?_
  intro f
  apply Quotient.sound
  exact Bond.induced_representative f.induced

/-- The actual quotient composition, independent of representatives. -/
noncomputable def quotientComp (b : QHom J K) (a : QHom I J) : QHom I K :=
  Quotient.liftOn₂ b a (fun g f ↦ Quotient.mk _ (comp g f))
    (fun _ _ _ _ hb ha ↦ Quotient.sound (kernel_comp ha hb))

theorem quotientToBond_comp (b : QHom J K) (a : QHom I J) :
    quotientToBond (quotientComp b a) = Bond.comp (quotientToBond b) (quotientToBond a) := by
  refine Quotient.inductionOn₂ b a ?_
  intro g f
  exact induced_comp g f

end Info
end BondChecks
