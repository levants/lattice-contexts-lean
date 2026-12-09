module

public import CharacterizationsChecks.Bitopology

/-! # The mixed context of a bispace -/

@[expose] public section

namespace CharacterizationsChecks.Bitopology

open Lean.Order Lean.Order.PartialOrder
open scoped Std.Internal.Order

variable {X Y : Type*} {τ σ : TopologicalSpace X} {τ' σ' : TopologicalSpace Y}

/-- The first topology's opens are exactly the second topology's closed sets. -/
def IsBispace (τ σ : TopologicalSpace X) : Prop :=
  ∀ S : Set X, τ.IsOpen S ↔ @IsClosed X σ S

/-- Mixed regularization fixes every first-open set in a bispace. -/
theorem bispace_extent_id (h : IsBispace τ σ) : (mixed τ σ).c = id := by
  funext U
  apply Subtype.ext
  rw [mixed_c, ((h U.val).mp U.property).closure_eq]
  exact @IsOpen.interior_eq X τ U.val U.property

/-- Dually, intent closure fixes every second-closed attribute. -/
theorem bispace_intent_id (h : IsBispace τ σ) : (mixed τ σ).d = id := by
  funext C
  apply Dual.ext
  apply Subtype.ext
  change ((mixed τ σ).F ((mixed τ σ).G C)).val.val = C.val.val
  rw [mixed_G, mixed_F]
  have hc := @MathlibTopology.attribute_isClosed X σ C
  exact congrArg Set.Mem (show @closure X σ (@interior X τ (Set.ofPred C.val.val)) =
    Set.ofPred C.val.val by rw [@IsOpen.interior_eq X τ _ ((h _).mpr hc), hc.closure_eq])

/-- On bispaces the object function admits a companion precisely when it preserves all joins. -/
theorem bispace_completion_iff (hx : IsBispace τ σ) (hy : IsBispace τ' σ')
    (f : Opens τ → Opens τ') :
    (∃ g, IsInfomorphism (mixed τ σ) (mixed τ' σ') f g) ↔ PreservesJoins f := by
  constructor
  · rintro ⟨g, hg⟩
    apply adjunction_preservesJoins (h := residual f)
    intro A B
    have hb : (mixed τ' σ').c B = B := congrFun (bispace_extent_id hy) B
    let b : Closed (mixed τ' σ').c := ⟨B, hb⟩
    exact ((normalized_le_iff _ f A b).symm.trans (normalized_adjunction hg A b))
  · intro hf
    refine ⟨_, (join_completion hf ?_).1⟩
    intro A
    rw [bispace_extent_id hx, bispace_extent_id hy]
    exact rel_refl

/-- In the object lattice the supremum is the literal union of the chosen opens. -/
theorem opens_sup_val (S : Opens τ → Prop) :
    (Sup S).val = ⋃₀ {s : Set X | ∃ U : Opens τ, S U ∧ U.val = s} := by
  let T : Set (Set X) := {s | ∃ U : Opens τ, S U ∧ U.val = s}
  let V : Opens τ :=
    ⟨⋃₀ T, τ.isOpen_sUnion _ (fun _ ⟨U, _, he⟩ ↦ he ▸ U.property)⟩
  apply Set.Subset.antisymm
  · exact (show Sup S ⊑ V from sup_le _ (fun U hU ↦
      Set.subset_sUnion_of_mem (show U.val ∈ T from ⟨U, hU, rfl⟩)))
  · exact Set.sUnion_subset (fun _ ⟨U, hU, he⟩ ↦ he ▸ (show U ⊑ Sup S from le_sup _ hU))

end CharacterizationsChecks.Bitopology
