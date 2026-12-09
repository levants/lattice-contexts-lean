module

public import CharacterizationsChecks.Examples
public import CharacterizationsChecks.PatternProjections

/-!
# Infomorphism laws: an integration smoke test

These lemmas formalize the incidence-law parts of identity and composition laws in Section 4.1.
They apply to arbitrary types and relations, so they require neither finiteness nor a lattice
structure. They do not formalize the manuscript's completion or adjunction theorems.
-/

public section

universe u v w x y z

namespace CharacterizationsChecks

/-- The manuscript's object-forward, attribute-backward infomorphism law. -/
def InfomorphismLaw {X : Type u} {U : Type v} {Y : Type w} {V : Type x}
    (I : X → U → Prop) (J : Y → V → Prop) (f : X → Y) (g : V → U) : Prop :=
  ∀ A attr, I A (g attr) ↔ J (f A) attr

/-- Identity functions satisfy the incidence law. -/
theorem infomorphism_identity {X : Type u} {U : Type v} (I : X → U → Prop) :
    InfomorphismLaw I I id id := by
  intro A attr
  exact Iff.rfl

/-- Object maps compose forward and attribute maps backward. -/
theorem infomorphism_composition
    {X : Type u} {U : Type v} {Y : Type w} {V : Type x} {Z : Type y} {W : Type z}
    {I : X → U → Prop} {J : Y → V → Prop} {K : Z → W → Prop}
    {f : X → Y} {g : V → U} {h : Y → Z} {p : W → V}
    (hfg : InfomorphismLaw I J f g) (hhp : InfomorphismLaw J K h p) :
    InfomorphismLaw I K (h ∘ f) (g ∘ p) := by
  intro A attr
  exact (hfg A (p attr)).trans (hhp (f A) attr)

#print axioms infomorphism_identity
#print axioms infomorphism_composition

end CharacterizationsChecks
