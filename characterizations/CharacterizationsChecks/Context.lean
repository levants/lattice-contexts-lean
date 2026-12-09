module

public import CharacterizationsChecks.Order

/-!
# Lattice-theoretic contexts

The relation is assumed downward closed with arbitrary-join-closed fibers. The Galois
maps, principal-fiber identities and closure laws are derived, not assumed.
-/

@[expose] public section

universe u v w x

namespace CharacterizationsChecks

open Lean.Order Lean.Order.PartialOrder

/-- Exactly the manuscript's Galois-ideal hypotheses (Section 3.1). -/
structure Context (X : Type u) (U : Type v) [CompleteLattice X] [CompleteLattice U] where
  incidence : X → U → Prop
  lower_left : ∀ {a b t}, a ⊑ b → incidence b t → incidence a t
  lower_right : ∀ {a s t}, s ⊑ t → incidence a t → incidence a s
  join_left : ∀ S t, (∀ a, S a → incidence a t) → incidence (Sup S) t
  join_right : ∀ a S, (∀ t, S t → incidence a t) → incidence a (Sup S)

namespace Context

variable {X : Type u} {U : Type v} [CompleteLattice X] [CompleteLattice U]

noncomputable def F (I : Context X U) (a : X) : U := Sup (I.incidence a)
noncomputable def G (I : Context X U) (t : U) : X := Sup (fun a ↦ I.incidence a t)
noncomputable def c (I : Context X U) (a : X) : X := I.G (I.F a)
noncomputable def d (I : Context X U) (t : U) : U := I.F (I.G t)

theorem incidence_iff_le_F (I : Context X U) (a : X) (t : U) :
    I.incidence a t ↔ t ⊑ I.F a := by
  constructor
  · exact le_sup _
  · intro h
    exact I.lower_right h (I.join_right a (I.incidence a) (fun _ ht ↦ ht))

theorem incidence_iff_le_G (I : Context X U) (a : X) (t : U) :
    I.incidence a t ↔ a ⊑ I.G t := by
  constructor
  · exact fun h ↦ le_sup (fun a ↦ I.incidence a t) h
  · intro h
    exact I.lower_left h (I.join_left (fun a ↦ I.incidence a t) t (fun _ ha ↦ ha))

theorem F_antitone (I : Context X U) {a b : X} (h : a ⊑ b) : I.F b ⊑ I.F a := by
  apply (I.incidence_iff_le_F a (I.F b)).mp
  exact I.lower_left h ((I.incidence_iff_le_F b (I.F b)).mpr rel_refl)

theorem G_antitone (I : Context X U) {s t : U} (h : s ⊑ t) : I.G t ⊑ I.G s := by
  apply (I.incidence_iff_le_G (I.G t) s).mp
  exact I.lower_right h ((I.incidence_iff_le_G (I.G t) t).mpr rel_refl)

theorem le_c (I : Context X U) (a : X) : a ⊑ I.c a :=
  (I.incidence_iff_le_G a (I.F a)).mp ((I.incidence_iff_le_F a (I.F a)).mpr rel_refl)

theorem le_d (I : Context X U) (t : U) : t ⊑ I.d t :=
  (I.incidence_iff_le_F (I.G t) t).mp ((I.incidence_iff_le_G (I.G t) t).mpr rel_refl)

theorem FGF (I : Context X U) (a : X) : I.F (I.G (I.F a)) = I.F a :=
  rel_antisymm (I.F_antitone (I.le_c a)) (I.le_d (I.F a))

theorem GFG (I : Context X U) (t : U) : I.G (I.F (I.G t)) = I.G t :=
  rel_antisymm (I.G_antitone (I.le_d t)) (I.le_c (I.G t))

theorem c_closure (I : Context X U) : Closure I.c where
  extensive := I.le_c
  mono _ _ h := I.G_antitone (I.F_antitone h)
  idem a := congrArg I.G (I.FGF a)

theorem d_closure (I : Context X U) : Closure I.d where
  extensive := I.le_d
  mono _ _ h := I.F_antitone (I.G_antitone h)
  idem t := congrArg I.F (I.GFG t)

theorem close_left (I : Context X U) (a : X) (t : U) :
    I.incidence (I.c a) t ↔ I.incidence a t := by
  rw [I.incidence_iff_le_G, I.incidence_iff_le_G]
  exact I.c_closure.le_closed_iff (I.GFG t)

theorem close_right (I : Context X U) (a : X) (t : U) :
    I.incidence a (I.d t) ↔ I.incidence a t := by
  rw [I.incidence_iff_le_F, I.incidence_iff_le_F]
  exact I.d_closure.le_closed_iff (I.FGF a)

def transpose (I : Context X U) : Context U X where
  incidence t a := I.incidence a t
  lower_left := I.lower_right
  lower_right := I.lower_left
  join_left S a h := I.join_right a S h
  join_right t S h := I.join_left S t h

end Context

variable {X : Type u} {U : Type v} {Y : Type w} {V : Type x}
variable [CompleteLattice X] [CompleteLattice U] [CompleteLattice Y] [CompleteLattice V]

/-- No monotonicity hypothesis is imposed on either component. -/
def IsInfomorphism (I : Context X U) (J : Context Y V) (f : X → Y) (g : V → U) : Prop :=
  ∀ a t, I.incidence a (g t) ↔ J.incidence (f a) t

theorem isInfomorphism_iff_le (I : Context X U) (J : Context Y V)
    (f : X → Y) (g : V → U) :
    IsInfomorphism I J f g ↔ ∀ a t, a ⊑ I.G (g t) ↔ f a ⊑ J.G t := by
  unfold IsInfomorphism
  simp only [Context.incidence_iff_le_G]

theorem transpose_infomorphism (I : Context X U) (J : Context Y V)
    (f : X → Y) (g : V → U) :
    IsInfomorphism I J f g ↔ IsInfomorphism J.transpose I.transpose g f := by
  exact ⟨fun h t a ↦ (h a t).symm, fun h a t ↦ (h t a).symm⟩

/-- Proposition 3.2, object-side inequality. -/
theorem infomorphism_continuous {I : Context X U} {J : Context Y V}
    {f : X → Y} {g : V → U} (h : IsInfomorphism I J f g) (a : X) :
    f (I.c a) ⊑ J.c (f a) := by
  apply (J.incidence_iff_le_G _ _).mp
  apply (h (I.c a) (J.F (f a))).mp
  apply (I.close_left a _).mpr
  apply (h a (J.F (f a))).mpr
  exact (J.incidence_iff_le_F _ _).mpr rel_refl

theorem infomorphism_attribute_continuous {I : Context X U} {J : Context Y V}
    {f : X → Y} {g : V → U} (h : IsInfomorphism I J f g) (t : V) :
    g (J.d t) ⊑ I.d (g t) :=
  infomorphism_continuous ((transpose_infomorphism I J f g).mp h) t

/-- Normalized monotonicity holds on the entire carrier, not only on closed inputs. -/
theorem normalized_mono {I : Context X U} {J : Context Y V}
    {f : X → Y} {g : V → U} (h : IsInfomorphism I J f g) :
    monotone (fun a ↦ J.c (f a)) := by
  intro a b hab
  apply (J.c_closure.le_closed_iff (J.c_closure.idem (f b))).mpr
  apply (J.incidence_iff_le_G _ _).mp
  apply (h a (J.F (f b))).mp
  apply I.lower_left hab
  apply (h b (J.F (f b))).mpr
  exact (J.incidence_iff_le_F _ _).mpr rel_refl

/-- Lemma 3.10 (object-side form). -/
theorem normalized_invariant {I : Context X U} {J : Context Y V}
    {f : X → Y} {g : V → U} (h : IsInfomorphism I J f g) (a : X) :
    J.c (f (I.c a)) = J.c (f a) := by
  apply rel_antisymm
  · have hb := J.c_closure.mono _ _ (infomorphism_continuous h a)
    rw [J.c_closure.idem] at hb
    exact hb
  · exact normalized_mono h _ _ (I.le_c a)

end CharacterizationsChecks
