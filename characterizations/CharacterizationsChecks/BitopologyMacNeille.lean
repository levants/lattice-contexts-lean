module

public import CharacterizationsChecks.Bitopology
public import Mathlib.Order.Completion
public import Mathlib.Topology.Bases

/-! # MacNeille cuts in the mixed open/closed context

The two basis hypotheses are pairwise zero-dimensionality (Bezhanishvili et al., Definition 2.4).
For a pairwise Stone representation the represented lattice is the first-open, second-closed
basis, ordered by inclusion. We prove the completion identification for this basis directly.
-/

@[expose] public section

namespace CharacterizationsChecks.Bitopology

variable {X : Type*} {τ σ : TopologicalSpace X}

def basicSets (τ σ : TopologicalSpace X) : Set (Set X) := {s | τ.IsOpen s ∧ @IsClosed X σ s}

abbrev Basic (τ σ : TopologicalSpace X) := {s : Set X // s ∈ basicSets τ σ}

abbrev BasisCondition (τ σ : TopologicalSpace X) :=
  @TopologicalSpace.IsTopologicalBasis X τ (basicSets τ σ)

abbrev Regular (τ σ : TopologicalSpace X) := (mixed τ σ).Extent

instance (τ σ : TopologicalSpace X) : PartialOrder (Regular τ σ) :=
  PartialOrder.lift (fun R ↦ R.val.val) (fun _ _ h ↦ Subtype.ext (Subtype.ext h))

/-- The first basis recovers the order on regular opens from the basic sets below them. -/
theorem below_basic_test (hτ : BasisCondition τ σ) (U : Opens τ) (T : Set X) :
    (∀ b : Basic τ σ, b.val ⊆ U.val → b.val ⊆ T) ↔ U.val ⊆ T := by
  constructor
  · intro h x hx
    obtain ⟨v, hv, hxv, hvU⟩ :=
      @TopologicalSpace.IsTopologicalBasis.exists_subset_of_mem_open X τ _ hτ _ _ hx U.property
    exact h ⟨v, hv⟩ hvU hxv
  · exact fun h _ hb ↦ hb.trans h

/-- Complementing second-basic neighborhoods recovers the order from basic upper bounds. -/
theorem above_basic_test (hσ : BasisCondition σ τ) (U : Opens τ) (R : Regular τ σ) :
    (∀ b : Basic τ σ, R.val.val ⊆ b.val → U.val ⊆ b.val) ↔ U.val ⊆ R.val.val := by
  constructor
  · intro h
    have incl : U.val ⊆ @closure X σ R.val.val := by
      intro x hx
      by_contra hnot
      have ho := @IsClosed.isOpen_compl X σ _ (@isClosed_closure X σ R.val.val)
      obtain ⟨v, hv, hxv, hvsub⟩ := hσ.exists_subset_of_mem_open hnot ho
      let b : Basic τ σ := ⟨vᶜ, @IsClosed.isOpen_compl X τ _ hv.2,
        @IsOpen.isClosed_compl X σ _ hv.1⟩
      have hRb : R.val.val ⊆ b.val := fun a ha hv ↦ hvsub hv (@subset_closure X σ _ a ha)
      exact h b hRb hx hxv
    have hfix := (mixed_c τ σ R.val).symm.trans (congrArg Subtype.val R.property)
    exact hfix ▸ @interior_maximal X τ _ _ incl U.property
  · exact fun h _ hb ↦ h.trans hb

/-- The cut of a regular open consists of the basic sets below and above it. -/
def regularCut (hτ : BasisCondition τ σ) (hσ : BasisCondition σ τ)
    (R : Regular τ σ) : DedekindCut (Basic τ σ) where
  extent := {b | b.val ⊆ R.val.val}
  intent := {b | R.val.val ⊆ b.val}
  upperPolar_extent := by
    ext b
    exact ⟨fun h ↦ (below_basic_test hτ R.val b.val).mp (fun _ hb ↦ h hb),
      fun h _ hb ↦ Set.Subset.trans hb h⟩
  lowerPolar_intent := by
    ext b
    exact ⟨fun h ↦ (above_basic_test hσ ⟨b.val, b.property.1⟩ R).mp (fun _ hd ↦ h hd),
      fun h _ hd ↦ Set.Subset.trans h hd⟩

theorem regularCut_le_iff (hτ : BasisCondition τ σ) (hσ : BasisCondition σ τ)
    (R S : Regular τ σ) : regularCut hτ hσ R ≤ regularCut hτ hσ S ↔ R ≤ S := by
  exact ⟨fun h ↦ (below_basic_test hτ R.val S.val.val).mp (fun _ hb ↦ h hb),
    fun h _ hb ↦ Set.Subset.trans hb h⟩

theorem regularCut_surjective (hτ : BasisCondition τ σ) (hσ : BasisCondition σ τ) :
    Function.Surjective (regularCut hτ hσ) := by
  intro A
  let T : Set (Set X) := {s | ∃ b ∈ A.left, b.val = s}
  let U : Opens τ := ⟨⋃₀ T, τ.isOpen_sUnion _ (fun _ ⟨b, _, he⟩ ↦ he ▸ b.property.1)⟩
  let R := (mixed τ σ).closeExtent U
  refine ⟨R, DedekindCut.ext ?_⟩
  ext b
  change b.val ⊆ R.val.val ↔ b ∈ A.left
  constructor
  · intro hb
    rw [← A.lowerBounds_right]
    intro d hd
    have incl : U.val ⊆ d.val := Set.sUnion_subset (fun _ ⟨e, he, h⟩ ↦
      h ▸ (show e ≤ d from Concept.rel_extent_intent (c := A) he hd))
    have hR : R.val.val ⊆ d.val := by
      change ((mixed τ σ).c U).val ⊆ d.val
      rw [mixed_c]
      exact (@interior_subset X τ _).trans (@closure_minimal X σ _ _ incl d.property.2)
    exact hb.trans hR
  · intro hb
    have hU := Set.subset_sUnion_of_mem (show b.val ∈ T from ⟨b, hb, rfl⟩)
    exact hU.trans ((mixed τ σ).le_c U)

/-- Under the two mixed basis hypotheses the regular opens are the MacNeille completion of β₁. -/
noncomputable def regularMacNeilleIso (hτ : BasisCondition τ σ) (hσ : BasisCondition σ τ) :
    Regular τ σ ≃o DedekindCut (Basic τ σ) :=
  OrderIso.ofSurjective (.ofMapLEIff _ (regularCut_le_iff hτ hσ))
    (regularCut_surjective hτ hσ)

/-- Embedding the mixed basic sets as regular opens. -/
def basicRegular (b : Basic τ σ) : Regular τ σ := by
  let U : Opens τ := ⟨b.val, b.property.1⟩
  refine ⟨U, Subtype.ext ?_⟩
  rw [mixed_c]
  change @interior X τ (@closure X σ b.val) = b.val
  rw [@IsClosed.closure_eq X σ _ b.property.2, @IsOpen.interior_eq X τ _ b.property.1]

theorem regularMacNeilleIso_basic (hτ : BasisCondition τ σ) (hσ : BasisCondition σ τ)
    (b : Basic τ σ) :
    regularMacNeilleIso hτ hσ (basicRegular b) = DedekindCut.principal b :=
  DedekindCut.ext rfl

variable {L M : Type*} [PartialOrder L] [PartialOrder M]

/-- Pull the upper and lower halves of a cut back along an order isomorphism. -/
def reindexCut (e : L ≃o M) (A : DedekindCut M) : DedekindCut L where
  extent := e ⁻¹' A.left
  intent := e ⁻¹' A.right
  upperPolar_extent := by
    ext b
    change (∀ ⦃a : L⦄, e a ∈ A.left → a ≤ b) ↔ e b ∈ A.right
    rw [← A.upperBounds_left]
    constructor
    · intro h x hx
      obtain ⟨a, rfl⟩ := e.surjective x
      exact e.monotone (h hx)
    · intro h a ha
      exact e.le_iff_le.mp (h ha)
  lowerPolar_intent := by
    ext a
    change (∀ ⦃b : L⦄, e b ∈ A.right → a ≤ b) ↔ e a ∈ A.left
    rw [← A.lowerBounds_right]
    constructor
    · intro h x hx
      obtain ⟨b, rfl⟩ := e.surjective x
      exact e.monotone (h hx)
    · intro h b hb
      exact e.le_iff_le.mp (h hb)

def reindexCutIso (e : L ≃o M) : DedekindCut M ≃o DedekindCut L where
  toFun := reindexCut e
  invFun := reindexCut e.symm
  left_inv A := DedekindCut.ext (Set.ext (fun x ↦ by
    change e (e.symm x) ∈ A.left ↔ x ∈ A.left
    rw [e.apply_symm_apply]))
  right_inv A := DedekindCut.ext (Set.ext (fun x ↦ by
    change e.symm (e x) ∈ A.left ↔ x ∈ A.left
    rw [e.symm_apply_apply]))
  map_rel_iff' := by
    intro A B
    change (∀ ⦃x : L⦄, e x ∈ A.left → e x ∈ B.left) ↔ A.left ⊆ B.left
    exact ⟨fun h x hx ↦ by obtain ⟨a, rfl⟩ := e.surjective x; exact h hx,
      fun h _ ha ↦ h ha⟩

/-- For a represented lattice the same isomorphism takes values in its own MacNeille cuts. -/
noncomputable def representedMacNeilleIso (hτ : BasisCondition τ σ) (hσ : BasisCondition σ τ)
    (e : L ≃o Basic τ σ) : Regular τ σ ≃o DedekindCut L :=
  (regularMacNeilleIso hτ hσ).trans (reindexCutIso e)

theorem representedMacNeilleIso_principal (hτ : BasisCondition τ σ) (hσ : BasisCondition σ τ)
    (e : L ≃o Basic τ σ) (a : L) :
    representedMacNeilleIso hτ hσ e (basicRegular (e a)) = DedekindCut.principal a := by
  apply DedekindCut.ext
  ext b
  change e b ≤ e a ↔ b ≤ a
  exact e.le_iff_le

end CharacterizationsChecks.Bitopology
