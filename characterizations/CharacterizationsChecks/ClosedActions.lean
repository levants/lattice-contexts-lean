module

public import CharacterizationsChecks.ClosureSystems

/-! # Companion existence, uniqueness on closed carriers, and the quotient kernel -/

@[expose] public section

namespace CharacterizationsChecks

open Lean.Order Lean.Order.PartialOrder
universe u v w z

variable {X : Type u} {U : Type v} {Y : Type w} {V : Type z}
  [CompleteLattice X] [CompleteLattice U]
  [CompleteLattice Y] [CompleteLattice V] {I : Context X U} {J : Context Y V}

theorem join_completion_iff {f : X → Y} (hf : PreservesJoins f) :
    (∃ g, IsInfomorphism I J f g) ↔ ∀ a, f (I.c a) ⊑ J.c (f a) :=
  ⟨fun ⟨_, h⟩ ↦ infomorphism_continuous h,
    fun hc ↦ ⟨_, (join_completion hf hc).1⟩⟩

theorem attribute_join_completion_iff {g : V → U} (hg : PreservesJoins g) :
    (∃ f, IsInfomorphism I J f g) ↔ ∀ t, g (J.d t) ⊑ I.d (g t) :=
  ⟨fun ⟨_, h⟩ ↦ infomorphism_attribute_continuous h,
    fun hc ↦ ⟨_, (attribute_join_completion hg hc).1⟩⟩

/-- Either closed component alone determines the kernel class. -/
theorem kernel_components_iff (a b : Hom I J) :
    (∀ x, J.c (a.obj x) = J.c (b.obj x)) ↔ (∀ t, I.d (a.attr t) = I.d (b.attr t)) := by
  constructor
  · intro ho
    have h : IsInfomorphism I J a.obj b.attr := fun x t ↦
      (b.law x t).trans (((J.close_left _ _).symm).trans
        ((ho x) ▸ J.close_left (a.obj x) t))
    exact fun t ↦ (companion_eq_normalization a.law t).symm.trans (companion_eq_normalization h t)
  · intro ha
    have h : IsInfomorphism I J a.obj b.attr := by
      intro x t
      rw [← I.close_right, ← ha t, I.close_right]
      exact a.law x t
    have ha' := (transpose_infomorphism I J _ _).mp h
    have hb' := (transpose_infomorphism I J _ _).mp b.law
    exact fun x ↦ (companion_eq_normalization ha' x).symm.trans (companion_eq_normalization hb' x)

/-- On a concept context, a join-preserving object map has exactly one companion. -/
theorem concept_completion_unique (f : I.Extent → J.Extent) :
    (∃ g, IsInfomorphism I.concept J.concept f g ∧
      ∀ k, IsInfomorphism I.concept J.concept f k → k = g) ↔ PreservesJoins f := by
  constructor
  · rintro ⟨g, hg, _⟩
    apply adjunction_preservesJoins (h := fun b ↦ I.concept.G (g (J.concept.F b)))
    intro a b
    have h := (isInfomorphism_iff_le _ _ _ _).mp hg a (J.concept.F b)
    change (a ⊑ _) ↔ f a ⊑ J.concept.c b at h
    rw [J.concept_c] at h
    exact h.symm
  · intro hf
    have hc : ∀ a, f (I.concept.c a) ⊑ J.concept.c (f a) := by
      intro a
      rw [I.concept_c, J.concept_c]
      exact rel_refl
    obtain ⟨g, hg⟩ := (join_completion_iff hf).mpr hc
    refine ⟨g, hg, fun k hk ↦ funext fun t ↦ ?_⟩
    have he := (companions_iff_same_normalization hg k).mp hk t
    simpa only [I.concept_d] using he

/-- The closed representative of an arrow on the original two carriers. -/
noncomputable def closeArrow (a : Hom I J) : Hom I J where
  obj x := J.c (a.obj x)
  attr t := I.d (a.attr t)
  law x t := (I.close_right _ _).trans ((a.law x t).trans (J.close_left _ _).symm)

theorem closeArrow_equivalent (a : Hom I J) : Hom.Equivalent (closeArrow a) a :=
  ⟨fun x ↦ J.c_closure.idem (a.obj x), fun t ↦ I.d_closure.idem (a.attr t)⟩

theorem closed_representative_unique (a b : Hom I J) (hab : Hom.Equivalent a b)
    (ho : ∀ x, J.c (b.obj x) = b.obj x) (ha : ∀ t, I.d (b.attr t) = b.attr t) :
    closeArrow a = b :=
  Hom.ext (funext fun x ↦ (hab.1 x).trans (ho x)) (funext fun t ↦ (hab.2 t).trans (ha t))

end CharacterizationsChecks
