module

public import CharacterizationsChecks.Bitopology

/-! # Representing a second-closed attribute by its open complement -/

@[expose] public section

namespace CharacterizationsChecks.Bitopology

open Lean.Order
open scoped Std.Internal.Order

variable {X : Type*}

/-- Complement of a second open, viewed as a reverse-ordered closed attribute. -/
def complementAttr (σ : TopologicalSpace X) (V : Opens σ) : Attrs σ :=
  ⟨⟨(· ∈ V.valᶜ), congrArg Set.Mem (@IsOpen.isClosed_compl X σ V.val V.property).closure_eq⟩⟩

/-- Every closed attribute has exactly one open representative, its complement. -/
def openAttrEquiv (σ : TopologicalSpace X) : Opens σ ≃ Attrs σ where
  toFun := complementAttr σ
  invFun C := ⟨(Set.ofPred C.val.val)ᶜ, (@MathlibTopology.attribute_isClosed X σ C).isOpen_compl⟩
  left_inv V := Subtype.ext (compl_compl V.val)
  right_inv C := Dual.ext (Subtype.ext (congrArg Set.Mem (compl_compl (Set.ofPred C.val.val))))

theorem complement_order_iff (σ : TopologicalSpace X) (U V : Opens σ) :
    complementAttr σ U ⊑ complementAttr σ V ↔ U ⊑ V := by
  change V.valᶜ ⊆ U.valᶜ ↔ U.val ⊆ V.val
  exact compl_le_compl_iff_le

/-- Under this change of attributes the two incidences agree for arbitrary input topologies. -/
theorem incidence_complement (τ σ : TopologicalSpace X) (U : Opens τ) (V : Opens σ) :
    (mixed τ σ).incidence U (complementAttr σ V) ↔ U.val ∩ V.val = ∅ := by
  rw [incidence]
  change U.val ⊆ V.valᶜ ↔ U.val ∩ V.val = ∅
  exact Set.subset_compl_iff_disjoint_right.trans Set.disjoint_iff_inter_eq_empty

end CharacterizationsChecks.Bitopology
