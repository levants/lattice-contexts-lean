module

public import CharacterizationsChecks.ClosureSystems
public import Std.Internal.Order.PropLattice

/-!
# Powerset lifts and continuous point maps

Predicates represent sets. Powersets have inclusion order; closure-system attributes still have
the explicit reverse order from `ClosureSystems`. The final results apply to all closure spaces,
so topological closures are special cases. No topological axiom is used as an extra assumption.
-/

@[expose] public section

universe u v w x

namespace CharacterizationsChecks

open Lean.Order Lean.Order.PartialOrder
open scoped Std.Internal.Order

/-- Union is the supremum for the bundled predicate-lattice instance. -/
theorem sup_predicate {M : Type u} (S : (M → Prop) → Prop) (x : M) :
    Sup S x ↔ ∃ A, S A ∧ A x := by
  constructor
  · have hb : Sup S ⊑ (fun y ↦ ∃ A, S A ∧ A y) :=
      sup_le S (fun A hA y hy ↦ ⟨A, hA, hy⟩)
    exact hb x
  · intro ⟨A, hA, hx⟩
    exact le_sup S hA x hx

def preimage {M : Type u} {N : Type v} (f : M → N) (B : N → Prop) : M → Prop :=
  fun x ↦ B (f x)

theorem image_preimage_adjunction {M : Type u} {N : Type v} (f : M → N) :
    Adjunction (image f) (preimage f) := by
  intro A B
  constructor
  · intro h a ha
    exact h (f a) ⟨a, ha, rfl⟩
  · intro h _ ⟨a, ha, he⟩
    exact he ▸ h a ha

theorem image_preservesJoins {M : Type u} {N : Type v} (f : M → N) :
    PreservesJoins (image f) := adjunction_preservesJoins (image_preimage_adjunction f)

theorem image_id {M : Type u} : image (fun a : M ↦ a) = (fun A ↦ A) := by
  apply funext
  intro A
  apply funext
  intro x
  apply propext
  exact ⟨fun ⟨_, h, he⟩ ↦ he ▸ h, fun h ↦ ⟨x, h, rfl⟩⟩

theorem image_comp {M : Type u} {N : Type v} {P : Type w} (f : M → N) (h : N → P) :
    image (fun x ↦ h (f x)) = (fun A ↦ image h (image f A)) := by
  apply funext
  intro A
  apply funext
  intro z
  apply propext
  constructor
  · intro ⟨a, ha, he⟩
    exact ⟨f a, ⟨a, ha, rfl⟩, he⟩
  · intro ⟨b, ⟨a, ha, he⟩, hz⟩
    exact ⟨a, ha, (congrArg h he).trans hz⟩

theorem preimage_id {M : Type u} : preimage (fun a : M ↦ a) = (fun A ↦ A) := rfl

theorem preimage_comp {M : Type u} {N : Type v} {P : Type w} (f : M → N) (h : N → P) :
    preimage (fun x ↦ h (f x)) = (fun B ↦ preimage f (preimage h B)) := rfl

/-- A direct-image function determines its point map, including on empty carriers. -/
theorem image_faithful {M : Type u} {N : Type v} {f g : M → N} (h : image f = image g) :
    f = g := by
  apply funext
  intro a
  have he := congrArg (fun F ↦ F (fun x ↦ x = a) (f a)) h
  have hmem : image f (fun x ↦ x = a) (f a) := ⟨a, rfl, rfl⟩
  have hg : image g (fun x ↦ x = a) (f a) := he ▸ hmem
  obtain ⟨x, hx, hfx⟩ := hg
  subst x
  exact hfx.symm

/-- The powerset lift of an ordinary formal context, with both lattices ordered by inclusion. -/
def powersetContext {M : Type u} {T : Type v} (R : M → T → Prop) :
    Context (M → Prop) (T → Prop) where
  incidence A B := ∀ a, A a → ∀ t, B t → R a t
  lower_left h hR a ha := hR a (h a ha)
  lower_right h hR a ha t ht := hR a ha t (h t ht)
  join_left S B h a ha := by
    obtain ⟨A, hA, ha⟩ := (sup_predicate S a).mp ha
    exact h A hA a ha
  join_right A S h a ha t ht := by
    obtain ⟨B, hB, ht⟩ := (sup_predicate S t).mp ht
    exact h B hB a ha t ht

theorem powerset_lift_law {M : Type u} {T : Type v} {N : Type w} {Q : Type x}
    {R : M → T → Prop} {S : N → Q → Prop} {f : M → N} {g : Q → T}
    (h : ∀ a t, R a (g t) ↔ S (f a) t) :
    IsInfomorphism (powersetContext R) (powersetContext S) (image f) (image g) := by
  intro A B
  constructor
  · intro hR _ ⟨a, ha, he⟩ t ht
    exact he ▸ (h a t).mp (hR a ha (g t) ⟨t, ht, rfl⟩)
  · intro hS a ha _ ⟨t, ht, he⟩
    exact he ▸ (h a t).mpr (hS (f a) ⟨a, ha, rfl⟩ t ht)

/-- Proposition 4.8: neither component loses its point map under the powerset lift. -/
theorem powerset_lift_faithful {M : Type u} {T : Type v} {N : Type w} {Q : Type x}
    {f h : M → N} {g p : Q → T} (hf : image f = image h) (hg : image g = image p) :
    f = h ∧ g = p := ⟨image_faithful hf, image_faithful hg⟩

/-- A closure-continuous point map gives the closed inverse-image attribute map. -/
noncomputable def pointHom {M : Type u} {N : Type v}
    (C : ClosureSpace (M → Prop)) (D : ClosureSpace (N → Prop)) (f : M → N)
    (hc : ∀ A, image f (C.c A) ⊑ D.c (image f A)) : Hom C.theta D.theta where
  obj := image f
  attr t := ⟨⟨preimage f t.val.val,
    ((C.continuous_iff_right_closed D (image_preimage_adjunction f)).mp hc)
      t.val.val t.val.property⟩⟩
  law A B := (image_preimage_adjunction f A B.val.val).symm

/-- Continuity is also necessary; an arbitrary companion cannot rescue a discontinuous point map. -/
theorem point_completion_iff {M : Type u} {N : Type v}
    (C : ClosureSpace (M → Prop)) (D : ClosureSpace (N → Prop)) (f : M → N) :
    (∃ g, IsInfomorphism C.theta D.theta (image f) g) ↔
      ∀ A, image f (C.c A) ⊑ D.c (image f A) := by
  constructor
  · intro ⟨g, h⟩ A
    have hc := infomorphism_continuous h A
    rw [C.theta_c, D.theta_c] at hc
    exact hc
  · intro hc
    exact ⟨(pointHom C D f hc).attr, (pointHom C D f hc).law⟩

/-- The faithful part of the topological functor assertion, for arbitrary closure spaces. -/
theorem pointHom_faithful {M : Type u} {N : Type v}
    (C : ClosureSpace (M → Prop)) (D : ClosureSpace (N → Prop)) {f h : M → N}
    (hf : ∀ A, image f (C.c A) ⊑ D.c (image f A))
    (hh : ∀ A, image h (C.c A) ⊑ D.c (image h A))
    (he : pointHom C D f hf = pointHom C D h hh) : f = h :=
  image_faithful (congrArg Hom.obj he)

/-- The closed direct-image/inverse-image adjunction, with no closure added to inverse images. -/
theorem point_closed_adjunction {M : Type u} {N : Type v}
    (C : ClosureSpace (M → Prop)) (D : ClosureSpace (N → Prop)) (f : M → N)
    (hc : ∀ A, image f (C.c A) ⊑ D.c (image f A)) :
    Adjunction (fun A : Closed C.c ↦ (⟨D.c (image f A.val), D.laws.idem _⟩ : Closed D.c))
      (fun B : Closed D.c ↦ (⟨preimage f B.val,
        ((C.continuous_iff_right_closed D (image_preimage_adjunction f)).mp hc)
          B.val B.property⟩ : Closed C.c)) :=
  C.closed_elements_adjunction D (image_preimage_adjunction f) hc

theorem pointHom_id {M : Type u} (C : ClosureSpace (M → Prop))
    (hc : ∀ A, image (fun x : M ↦ x) (C.c A) ⊑ C.c (image (fun x : M ↦ x) A)) :
    pointHom C C (fun x ↦ x) hc = Hom.id C.theta := by
  apply Hom.ext
  · exact image_id
  · exact funext (fun _ ↦ Dual.ext (Subtype.ext rfl))

theorem point_continuous_comp {M : Type u} {N : Type v} {P : Type w}
    (C : ClosureSpace (M → Prop)) (D : ClosureSpace (N → Prop))
    (E : ClosureSpace (P → Prop)) (f : M → N) (h : N → P)
    (hf : ∀ A, image f (C.c A) ⊑ D.c (image f A))
    (hh : ∀ B, image h (D.c B) ⊑ E.c (image h B)) :
    ∀ A, image (fun x ↦ h (f x)) (C.c A) ⊑ E.c (image (fun x ↦ h (f x)) A) := by
  intro A
  rw [image_comp]
  exact rel_trans ((adjunction_mono (image_preimage_adjunction h)).1 _ _ (hf A)) (hh _)

theorem pointHom_comp {M : Type u} {N : Type v} {P : Type w}
    (C : ClosureSpace (M → Prop)) (D : ClosureSpace (N → Prop))
    (E : ClosureSpace (P → Prop)) (f : M → N) (h : N → P)
    (hf : ∀ A, image f (C.c A) ⊑ D.c (image f A))
    (hh : ∀ B, image h (D.c B) ⊑ E.c (image h B))
    (hcomp : ∀ A, image (fun x ↦ h (f x)) (C.c A) ⊑
      E.c (image (fun x ↦ h (f x)) A)) :
    pointHom C E (fun x ↦ h (f x)) hcomp = Hom.comp (pointHom D E h hh) (pointHom C D f hf) := by
  apply Hom.ext
  · exact image_comp f h
  · exact funext (fun _ ↦ Dual.ext (Subtype.ext rfl))

end CharacterizationsChecks
