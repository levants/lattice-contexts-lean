module

public import CharacterizationsChecks.Diamond
public import Mathlib.Data.Fintype.Pi

/-! # Counting the four companions of the identity in Example 3.20 -/

@[expose] public section

namespace CharacterizationsChecks.Diamond

open scoped Std.Internal.Order

/-- All companions over the identity in the diamond example. -/
abbrev Companions := {g : M → E → Prop //
  IsInfomorphism (source project project_joins) (target M) id g}

/-- A Boolean subset of the three points with at least two members. -/
abbrev Choices := {s : Fin 3 → Bool // ∃ i j, s i = true ∧ s j = true ∧ i ≠ j}

/-- Reading the image of the top gives a bijection onto the four possible lifts. -/
noncomputable def companionEquiv : Companions ≃ Choices := by
  classical
  let encode (g : Companions) : Choices :=
    ⟨fun i ↦ decide (g.val whole i), by
      simp only [decide_eq_true_eq]
      exact (top_fiber _).mp ((companion_iff_section _ _ _).mp g.property whole)⟩
  apply Equiv.ofBijective encode
  constructor
  · intro g h he
    apply Subtype.ext
    funext D
    by_cases hd : D = whole
    · subst D
      funext i
      have hi := congrArg (fun s : Choices ↦ s.val i) he
      exact propext (by simpa [encode] using congrArg (fun b ↦ b = true) hi)
    · exact (forced ((companion_iff_section _ _ _).mp g.property D) hd).trans
        (forced ((companion_iff_section _ _ _).mp h.property D) hd).symm
  · intro s
    obtain ⟨g, hg, hs⟩ := section_with_top (fun i ↦ s.val i = true) s.property
    refine ⟨⟨g, hg⟩, Subtype.ext ?_⟩
    funext i
    simp [encode, hs]

noncomputable instance : Fintype Companions := Fintype.ofEquiv _ companionEquiv.symm

/-- Count the companions themselves, including the inclusion. -/
theorem companion_count : Fintype.card Companions = 4 := by
  rw [Fintype.card_congr companionEquiv]
  decide

end CharacterizationsChecks.Diamond
