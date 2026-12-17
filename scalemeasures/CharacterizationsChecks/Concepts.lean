module

public import CharacterizationsChecks.Completion

/-!
# Concept lattices and their adjunction

The fixed-point carrier is used for the concept lattice, with its complete lattice structure.
The explicit concept-pair representation and its inverse are included below.
-/

@[expose] public section

universe u v w x

namespace CharacterizationsChecks

open Lean.Order Lean.Order.PartialOrder

variable {X : Type u} {U : Type v} {Y : Type w} {V : Type x}
variable [CompleteLattice X] [CompleteLattice U] [CompleteLattice Y] [CompleteLattice V]

namespace Context

/-- Concept extents, carrying the inherited order. -/
def Extent (I : Context X U) := Closed I.c

/-- Concept intents, carrying the inherited order. -/
def Intent (I : Context X U) := Closed I.d

noncomputable instance (I : Context X U) : CompleteLattice I.Extent :=
  closedCompleteLattice I.c_closure

noncomputable instance (I : Context X U) : CompleteLattice I.Intent :=
  closedCompleteLattice I.d_closure

/-- The manuscript's pairs, with no choice of representative implicit in the definition. -/
structure Concept (I : Context X U) where
  extent : X
  intent : U
  extent_eq : I.G intent = extent
  intent_eq : I.F extent = intent

noncomputable def toConcept (I : Context X U) (a : I.Extent) : I.Concept :=
  ⟨a.val, I.F a.val, a.property, rfl⟩

noncomputable def toExtent (I : Context X U) (a : I.Concept) : I.Extent :=
  ⟨a.extent, by change I.G (I.F a.extent) = a.extent; rw [a.intent_eq, a.extent_eq]⟩

theorem toExtent_toConcept (I : Context X U) (a : I.Extent) :
    I.toExtent (I.toConcept a) = a := Subtype.ext rfl

theorem toConcept_toExtent (I : Context X U) (a : I.Concept) :
    I.toConcept (I.toExtent a) = a := by
  cases a with
  | mk a t hG hF =>
    cases hF
    rfl

theorem concept_order (I : Context X U) (a b : I.Concept) :
    a.extent ⊑ b.extent ↔ b.intent ⊑ a.intent := by
  constructor
  · intro h
    have he := I.F_antitone h
    rw [a.intent_eq, b.intent_eq] at he
    exact he
  · intro h
    have he := I.G_antitone h
    rw [a.extent_eq, b.extent_eq] at he
    exact he

end Context

noncomputable def conceptLeft (J : Context Y V) (f : X → Y) (I : Context X U)
    (a : I.Extent) : J.Extent := ⟨J.c (f a.val), J.c_closure.idem _⟩

noncomputable def conceptRight (I : Context X U) (J : Context Y V) (g : V → U)
    (b : J.Extent) : I.Extent := ⟨I.G (g (J.F b.val)), I.GFG _⟩

/-- Theorem 3.16, under the explicit extent/concept-pair identification above. -/
theorem concept_adjunction {I : Context X U} {J : Context Y V} {f : X → Y} {g : V → U}
    (h : IsInfomorphism I J f g) :
    Adjunction (conceptLeft J f I) (conceptRight I J g) := by
  intro a b
  change J.c (f a.val) ⊑ b.val ↔ a.val ⊑ I.G (g (J.F b.val))
  rw [J.c_closure.le_closed_iff b.property]
  have he := (isInfomorphism_iff_le I J f g).mp h a.val (J.F b.val)
  have hb : J.G (J.F b.val) = b.val := b.property
  rw [hb] at he
  exact he.symm

/-- Corollary 3.17, join preservation and both monotonicity assertions. -/
theorem concept_adjoint_properties {I : Context X U} {J : Context Y V}
    {f : X → Y} {g : V → U} (h : IsInfomorphism I J f g) :
    monotone (conceptLeft J f I) ∧ monotone (conceptRight I J g) ∧
      PreservesJoins (conceptLeft J f I) := by
  have ha := concept_adjunction h
  exact ⟨(adjunction_mono ha).1, (adjunction_mono ha).2, adjunction_preservesJoins ha⟩

/-- A right adjoint preserves arbitrary meets, expressed using the bundled infimum. -/
theorem adjunction_preservesMeets {A : Type u} {B : Type v}
    [CompleteLattice A] [CompleteLattice B] {f : A → B} {g : B → A}
    (h : Adjunction f g) (S : B → Prop) : g (inf S) = inf (image g S) := by
  apply rel_antisymm
  · apply le_inf
    intro _ ⟨b, hb, he⟩
    exact he ▸ (adjunction_mono h).2 _ _ (inf_le hb)
  · apply (h _ _).mp
    apply le_inf
    intro b hb
    apply (h _ _).mpr
    exact inf_le ⟨b, hb, rfl⟩

theorem concept_right_preservesMeets {I : Context X U} {J : Context Y V}
    {f : X → Y} {g : V → U} (h : IsInfomorphism I J f g) (S : J.Extent → Prop) :
    conceptRight I J g (inf S) = inf (image (conceptRight I J g) S) :=
  adjunction_preservesMeets (concept_adjunction h) S

/-- Proposition 3.18, incidence on the closed carriers. -/
theorem concept_incidence {I : Context X U} {J : Context Y V}
    {f : X → Y} {g : V → U} (h : IsInfomorphism I J f g) (a : I.Extent) (t : J.Intent) :
    I.incidence a.val (I.d (g t.val)) ↔ J.incidence (J.c (f a.val)) t.val :=
  (I.close_right _ _).trans ((h _ _).trans (J.close_left _ _).symm)

end CharacterizationsChecks
