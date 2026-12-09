module

public import CharacterizationsChecks.SpatialAttributes
public import Mathlib.Topology.Constructions

/-! # A nonmonotone transposition of opens of the Cantor space in Example 5.10 -/

@[expose] public section

namespace CharacterizationsChecks.CantorTransposition

open Bitopology
open scoped Std.Internal.Order

/-- Binary sequences with the product of the discrete two-point topologies. -/
abbrev Point := ℕ → Bool

abbrev τ : TopologicalSpace Point := inferInstance
abbrev Space := Opens τ
noncomputable abbrev I := mixed τ τ

def whole : Space := ⟨Set.univ, isOpen_univ⟩
def puncture (p : Point) : Space := ⟨{p}ᶜ, isOpen_compl_singleton⟩

theorem puncture_proper (p : Point) : (puncture p).val ⊂ whole.val := by
  apply Set.ssubset_univ_iff.mpr
  intro he
  have hp : p ∈ (puncture p).val := he ▸ Set.mem_univ p
  exact hp rfl

/-- A finite-coordinate neighborhood cannot distinguish a sequence from all other sequences. -/
theorem puncture_dense (p : Point) : Dense (puncture p).val := by
  apply dense_compl_singleton_iff_not_open.mpr
  intro ho
  obtain ⟨s, hs⟩ := exists_finset_piecewise_mem_of_mem_nhds
    (ho.mem_nhds (Set.mem_singleton p)) (fun n ↦ !(p n))
  obtain ⟨n, hn⟩ := s.exists_notMem
  have he := congrFun (Set.mem_singleton_iff.mp hs) n
  simp [Finset.piecewise, hn] at he

/-- The closed attributes containing the punctured space are precisely those equal to the whole. -/
theorem closed_contains_puncture_iff (p : Point) (C : Attrs τ) :
    (puncture p).val ⊆ Set.ofPred C.val.val ↔ Set.ofPred C.val.val = Set.univ := by
  have hc := MathlibTopology.attribute_isClosed C
  rw [← hc.closure_subset_iff, (puncture_dense p).closure_eq]
  exact Set.univ_subset_iff

/-- Interchange the punctured open and the whole space and fix every other open. -/
noncomputable def transposeOpen (p : Point) : Space → Space := by
  classical
  exact fun A ↦ Equiv.swap (puncture p) whole A

theorem transpose_puncture (p : Point) : transposeOpen p (puncture p) = whole := by
  classical
  exact Equiv.swap_apply_left (puncture p) whole

theorem transpose_whole (p : Point) : transposeOpen p whole = puncture p := by
  classical
  exact Equiv.swap_apply_right (puncture p) whole

theorem transpose_other {p : Point} {A : Space} (hp : A ≠ puncture p) (hw : A ≠ whole) :
    transposeOpen p A = A := by
  classical
  exact Equiv.swap_apply_of_ne_of_ne hp hw

theorem transpose_not_monotone (p : Point) : ¬ Lean.Order.monotone (transposeOpen p) := by
  intro h
  have he := h (puncture p) whole (puncture_proper p).le
  rw [transpose_puncture, transpose_whole] at he
  exact (puncture_proper p).not_ge he

theorem transposed_closure (p : Point) (A : Space) :
    closure (transposeOpen p A).val = closure A.val := by
  by_cases hp : A = puncture p
  · subst A
    rw [transpose_puncture, (puncture_dense p).closure_eq]
    exact closure_univ
  by_cases hw : A = whole
  · subst A
    rw [transpose_whole, (puncture_dense p).closure_eq]
    exact closure_univ.symm
  rw [transpose_other hp hw]

theorem normalized_transpose (p : Point) : I.c ∘ transposeOpen p = I.c := by
  funext A
  apply Subtype.ext
  exact (mixed_c τ τ _).trans
    ((congrArg interior (transposed_closure p A)).trans (mixed_c τ τ A).symm)

theorem transpose_infomorphism (p : Point) : IsInfomorphism I I (transposeOpen p) id := by
  intro A C
  exact (I.close_left A C).symm.trans
    ((congrFun (normalized_transpose p) A) ▸ I.close_left (transposeOpen p A) C)

theorem regular_open_action (p : Point) : conceptLeft I (transposeOpen p) I = id := by
  funext R
  exact Subtype.ext ((congrFun (normalized_transpose p) R.val).trans R.property)

/-- In open/open coordinates the transposition preserves the consistency relation. -/
theorem transpose_consistency (p : Point) (A V : Space) :
    A.val ∩ V.val = ∅ ↔ (transposeOpen p A).val ∩ V.val = ∅ := by
  rw [← incidence_complement τ τ A V, ← incidence_complement τ τ (transposeOpen p A) V]
  exact transpose_infomorphism p A (complementAttr τ V)

/-- The whole and the empty open cover Cantor space before the swap and fail to cover it after. -/
theorem transpose_fails_totality (p : Point) :
    whole.val ∪ ∅ = Set.univ ∧ (transposeOpen p whole).val ∪ ∅ ≠ Set.univ := by
  simp only [Set.union_empty, transpose_whole]
  exact ⟨rfl, (puncture_proper p).ne⟩

end CharacterizationsChecks.CantorTransposition
