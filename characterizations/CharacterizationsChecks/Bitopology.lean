module

public import CharacterizationsChecks.ClosedFactorization
public import CharacterizationsChecks.MathlibTopology

/-! # Mixed open/closed incidence for two topologies (Example 5.10) -/

@[expose] public section

namespace CharacterizationsChecks.Bitopology

open Lean.Order
open scoped Std.Internal.Order

variable {X Y : Type*}

/-- Opens of the first topology, ordered by inclusion. -/
def Opens (τ : TopologicalSpace X) := {s : Set X // τ.IsOpen s}

noncomputable instance (τ : TopologicalSpace X) : Lean.Order.CompleteLattice (Opens τ) where
  rel a b := a.val ⊆ b.val
  rel_refl := fun h ↦ h
  rel_trans h k _ hx := k (h hx)
  rel_antisymm h k := Subtype.ext (Set.Subset.antisymm h k)
  has_sup S := by
    let T : Set (Set X) := {s | ∃ U : Opens τ, S U ∧ U.val = s}
    refine ⟨⟨⋃₀ T, τ.isOpen_sUnion _ (fun _ ⟨U, _, he⟩ ↦ he ▸ U.property)⟩, ?_⟩
    intro V
    exact ⟨fun h U hU ↦ (Set.subset_sUnion_of_mem (show U.val ∈ T from ⟨U, hU, rfl⟩)).trans h,
      fun h ↦ Set.sUnion_subset (fun _ ⟨U, hU, he⟩ ↦ he ▸ h U hU)⟩

/-- Closed sets of the second topology, with the attribute order reversed. -/
abbrev Attrs (σ : TopologicalSpace X) := (@MathlibTopology.topologicalClosure X σ).Attrs

noncomputable def closeOpen (τ σ : TopologicalSpace X) (U : Opens τ) : Attrs σ :=
  ⟨⟨(· ∈ @closure X σ U.val), congrArg Set.Mem (@closure_closure X σ U.val)⟩⟩

noncomputable def interiorAttr (τ σ : TopologicalSpace X) (C : Attrs σ) : Opens τ :=
  ⟨@interior X τ (Set.ofPred C.val.val), @isOpen_interior X τ (Set.ofPred C.val.val)⟩

theorem galois (τ σ : TopologicalSpace X) (U : Opens τ) (C : Attrs σ) :
    C ⊑ closeOpen τ σ U ↔ U ⊑ interiorAttr τ σ C := by
  have hc := @MathlibTopology.attribute_isClosed X σ C
  change @closure X σ U.val ⊆ Set.ofPred C.val.val ↔ U.val ⊆ @interior X τ (Set.ofPred C.val.val)
  constructor
  · intro h
    exact @interior_maximal X τ _ _ ((@subset_closure X σ _).trans h) U.property
  · intro h
    exact @closure_minimal X σ _ _ (h.trans (@interior_subset X τ _)) hc

noncomputable def mixed (τ σ : TopologicalSpace X) : Context (Opens τ) (Attrs σ) :=
  Context.ofGalois (closeOpen τ σ) (interiorAttr τ σ) (galois τ σ)

theorem incidence (τ σ : TopologicalSpace X) (U : Opens τ) (C : Attrs σ) :
    (mixed τ σ).incidence U C ↔ U.val ⊆ Set.ofPred C.val.val := by
  change U.val ⊆ @interior X τ (Set.ofPred C.val.val) ↔ U.val ⊆ Set.ofPred C.val.val
  exact ⟨fun h ↦ h.trans (@interior_subset X τ _),
    fun h ↦ @interior_maximal X τ _ _ h U.property⟩

theorem mixed_F (τ σ : TopologicalSpace X) (U : Opens τ) :
    (mixed τ σ).F U = closeOpen τ σ U :=
  Context.ofGalois_F (closeOpen τ σ) (interiorAttr τ σ) (galois τ σ) U

theorem mixed_G (τ σ : TopologicalSpace X) (C : Attrs σ) :
    (mixed τ σ).G C = interiorAttr τ σ C :=
  Context.ofGalois_G (closeOpen τ σ) (interiorAttr τ σ) (galois τ σ) C

theorem mixed_c (τ σ : TopologicalSpace X) (U : Opens τ) :
    ((mixed τ σ).c U).val = @interior X τ (@closure X σ U.val) := by
  change ((mixed τ σ).G ((mixed τ σ).F U)).val = _
  rw [mixed_F, mixed_G]
  rfl

/-- Normalization factors uniquely through the two regular-open lattices. -/
theorem mixed_factorization_iff (τ σ : TopologicalSpace X) (τ' σ' : TopologicalSpace Y)
    (f : Opens τ → Opens τ') :
    let I := mixed τ σ
    let J := mixed τ' σ'
    (∃ g, IsInfomorphism I J f g) ↔
      ∃! H : I.Extent → J.Extent,
        PreservesJoins H ∧ ∀ U, J.closeExtent (f U) = H (I.closeExtent U) :=
  context_factorization_iff (mixed τ σ) (mixed τ' σ') f

end CharacterizationsChecks.Bitopology
