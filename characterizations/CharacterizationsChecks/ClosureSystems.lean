module

public import CharacterizationsChecks.Quotient

/-!
# Closure-system contexts

Attribute order is reversed explicitly; it is never silently identified with extent order.
These constructions formalize Section 5.1 independently of powersets or topology.
-/

@[expose] public section

universe u v

namespace CharacterizationsChecks

open Lean.Order Lean.Order.PartialOrder

structure Dual (X : Type u) where
  val : X

theorem Dual.ext {X : Type u} {a b : Dual X} (h : a.val = b.val) : a = b := by
  cases a
  cases b
  cases h
  rfl

instance {X : Type u} [PartialOrder X] : PartialOrder (Dual X) where
  rel a b := b.val ⊑ a.val
  rel_refl := rel_refl
  rel_trans h k := rel_trans k h
  rel_antisymm h k := Dual.ext (rel_antisymm k h)

noncomputable instance {X : Type u} [CompleteLattice X] : CompleteLattice (Dual X) where
  toPartialOrder := inferInstance
  has_sup S := by
    refine ⟨⟨inf (fun x ↦ ∃ a : Dual X, S a ∧ a.val = x)⟩, ?_⟩
    intro b
    change b.val ⊑ inf _ ↔ ∀ a, S a → b.val ⊑ a.val
    constructor
    · intro h a ha
      exact rel_trans h (inf_le ⟨a, ha, rfl⟩)
    · intro h
      exact le_inf (fun _ ⟨a, ha, he⟩ ↦ he ▸ h a ha)

/-- A complete lattice equipped with precisely the three closure laws. -/
structure ClosureSpace (X : Type u) [CompleteLattice X] where
  c : X → X
  laws : Closure c

namespace ClosureSpace

variable {X : Type u} {Y : Type v} [CompleteLattice X] [CompleteLattice Y]

def Attrs (C : ClosureSpace X) := Dual (Closed C.c)

noncomputable instance (C : ClosureSpace X) : CompleteLattice C.Attrs := by
  let _ := closedCompleteLattice C.laws
  exact inferInstanceAs (CompleteLattice (Dual (Closed C.c)))

/-- The context Theta(X,c), with reverse-ordered fixed points as attributes. -/
noncomputable def theta (C : ClosureSpace X) : Context X C.Attrs :=
  Context.ofGalois (fun a ↦ ⟨⟨C.c a, C.laws.idem a⟩⟩) (fun t ↦ t.val.val)
    (fun _ t ↦ C.laws.le_closed_iff t.val.property)

theorem theta_F (C : ClosureSpace X) (a : X) :
    C.theta.F a = (⟨⟨C.c a, C.laws.idem a⟩⟩ : C.Attrs) :=
  Context.ofGalois_F (X := X) (U := C.Attrs) _ _ _ a

theorem theta_G (C : ClosureSpace X) (t : C.Attrs) : C.theta.G t = t.val.val :=
  Context.ofGalois_G (X := X) (U := C.Attrs) _ _ _ t

theorem theta_c (C : ClosureSpace X) (a : X) : C.theta.c a = C.c a := by
  exact (congrArg C.theta.G (C.theta_F a)).trans (C.theta_G _)

theorem theta_d (C : ClosureSpace X) (t : C.Attrs) : C.theta.d t = t := by
  exact (congrArg C.theta.F (C.theta_G t)).trans
    ((C.theta_F t.val.val).trans (Dual.ext (Subtype.ext t.val.property)))

/-- Corollary 5.3, generalized to any stated order adjunction. -/
theorem continuous_iff_right_closed (C : ClosureSpace X) (D : ClosureSpace Y)
    {f : X → Y} {h : Y → X} (ha : Adjunction f h) :
    (∀ a, f (C.c a) ⊑ D.c (f a)) ↔ ∀ b, D.c b = b → C.c (h b) = h b := by
  constructor
  · intro hc b hb
    apply rel_antisymm
    · apply (ha _ _).mp
      have h' : D.c (f (h b)) ⊑ b :=
        (D.laws.le_closed_iff hb).mpr ((ha _ _).mpr rel_refl)
      exact rel_trans (hc _) h'
    · exact C.laws.extensive _
  · intro hr a
    have hu : a ⊑ h (D.c (f a)) := (ha _ _).mp (D.laws.extensive _)
    apply (ha _ _).mpr
    exact (C.laws.le_closed_iff (hr _ (D.laws.idem _))).mpr hu

noncomputable def residualAttribute (C : ClosureSpace X) (D : ClosureSpace Y) (f : X → Y)
    (hf : PreservesJoins f) (hc : ∀ a, f (C.c a) ⊑ D.c (f a)) (t : D.Attrs) : C.Attrs :=
  ⟨⟨residual f t.val.val,
    ((C.continuous_iff_right_closed D (preservesJoins_adjunction hf)).mp hc)
      t.val.val t.val.property⟩⟩

/-- Proposition 5.2 and the explicit residual formula in Corollary 5.3. -/
theorem theta_completion (C : ClosureSpace X) (D : ClosureSpace Y) {f : X → Y}
    (hf : PreservesJoins f) (hc : ∀ a, f (C.c a) ⊑ D.c (f a)) :
    IsInfomorphism C.theta D.theta f (C.residualAttribute D f hf hc) := by
  intro a t
  change a ⊑ residual f t.val.val ↔ f a ⊑ t.val.val
  exact (preservesJoins_adjunction hf a t.val.val).symm

theorem theta_companion_unique (C : ClosureSpace X) (D : ClosureSpace Y) {f : X → Y}
    {g h : D.Attrs → C.Attrs} (hg : IsInfomorphism C.theta D.theta f g)
    (hh : IsInfomorphism C.theta D.theta f h) : g = h := by
  apply funext
  intro t
  have he := (companions_iff_same_normalization hg h).mp hh t
  rw [C.theta_d, C.theta_d] at he
  exact he.symm

/-- The concept pairs are exactly the diagonal pairs at closed values. -/
theorem theta_concept_diagonal (C : ClosureSpace X) (a : C.theta.Concept) :
    a.extent = a.intent.val.val ∧ C.c a.extent = a.extent := by
  have he : a.intent.val.val = a.extent := (C.theta_G a.intent).symm.trans a.extent_eq
  refine ⟨he.symm, ?_⟩
  have hf := congrArg (fun t : C.Attrs ↦ t.val.val) a.intent_eq
  have hF := congrArg (fun t : C.Attrs ↦ t.val.val) (C.theta_F a.extent)
  exact hF.symm.trans (hf.trans he)

/-- Corollary 5.4, written on the explicitly identified fixed-point carriers. -/
theorem closed_elements_adjunction (C : ClosureSpace X) (D : ClosureSpace Y)
    {f : X → Y} {h : Y → X} (ha : Adjunction f h)
    (hc : ∀ a, f (C.c a) ⊑ D.c (f a)) :
    Adjunction (fun a : Closed C.c ↦ (⟨D.c (f a.val), D.laws.idem _⟩ : Closed D.c))
      (fun b : Closed D.c ↦ (⟨h b.val,
        ((C.continuous_iff_right_closed D ha).mp hc) b.val b.property⟩ : Closed C.c)) := by
  intro a b
  exact (D.laws.le_closed_iff b.property).trans (ha a.val b.val)

/-- Example 5.6: a refinement of closure gives the identity/inclusion infomorphism. -/
noncomputable def refinementHom (C D : ClosureSpace X) (hcd : ∀ a, C.c a ⊑ D.c a) :
    Hom C.theta D.theta where
  obj a := a
  attr t := ⟨⟨t.val.val, rel_antisymm
    (rel_trans (hcd t.val.val) (PartialOrder.rel_of_eq t.val.property))
    (C.laws.extensive _)⟩⟩
  law _ _ := Iff.rfl

def identityClosure (X : Type u) [CompleteLattice X] : ClosureSpace X :=
  ⟨fun a ↦ a, ⟨fun _ ↦ rel_refl, fun _ _ h ↦ h, fun _ ↦ rfl⟩⟩

/-- Example 5.5: the order-context law is exactly an order adjunction. -/
theorem order_context_iff (f : X → Y) (g : Y → X) :
    IsInfomorphism (identityClosure X).theta (identityClosure Y).theta f
      (fun t ↦ ⟨⟨g t.val.val, rfl⟩⟩) ↔ Adjunction f g := by
  constructor
  · intro h a b
    exact (h a ⟨⟨b, rfl⟩⟩).symm
  · intro h a t
    exact (h a t.val.val).symm

end ClosureSpace

end CharacterizationsChecks
