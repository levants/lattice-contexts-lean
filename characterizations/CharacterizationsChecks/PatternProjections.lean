module

public import CharacterizationsChecks.Independence

/-!
# Complete pattern descriptions and image-lattice projections

The attribute carrier after projection consists of the fixed points of a kernel operator.
Its meets are computed by projecting ambient meets; no ambient-meet preservation is assumed.
-/

@[expose] public section

universe u v

namespace CharacterizationsChecks.PatternProjections

open Lean.Order Lean.Order.PartialOrder
open scoped Std.Internal.Order

variable {D : Type v} [CompleteLattice D]

/-- Exactly monotonicity, contractivity and idempotence of a pattern projection. -/
structure Kernel (ψ : D → D) : Prop where
  mono : monotone ψ
  contractive : ∀ d, ψ d ⊑ d
  idem : ∀ d, ψ (ψ d) = ψ d

/-- For a fixed description, testing before or after projection is equivalent. -/
theorem fixed_le_iff {ψ : D → D} (h : Kernel ψ) (u : Closed ψ) (d : D) :
    u.val ⊑ d ↔ u.val ⊑ ψ d := by
  constructor
  · intro hud
    have hm := h.mono _ _ hud
    rw [u.property] at hm
    exact hm
  · intro hud
    exact rel_trans hud (h.contractive d)

/-- Arbitrary joins of fixed points are fixed, including the empty join. -/
theorem sup_fixed {ψ : D → D} (h : Kernel ψ) (S : Closed ψ → Prop) :
    ψ (Sup (fun d ↦ ∃ u : Closed ψ, S u ∧ u.val = d)) =
      Sup (fun d ↦ ∃ u : Closed ψ, S u ∧ u.val = d) := by
  apply rel_antisymm (h.contractive _)
  apply sup_le
  intro d hd
  obtain ⟨u, hu, rfl⟩ := hd
  exact (fixed_le_iff h u _).mp (le_sup _ ⟨u, hu, rfl⟩)

/-- The complete lattice structure retains the inherited fixed-point order. -/
@[instance_reducible] noncomputable def fixedCompleteLattice {ψ : D → D}
    (h : Kernel ψ) : CompleteLattice (Closed ψ) where
  toPartialOrder := inferInstance
  has_sup S := by
    refine ⟨⟨Sup (fun d ↦ ∃ u : Closed ψ, S u ∧ u.val = d), sup_fixed h S⟩, ?_⟩
    intro b
    constructor
    · intro hb u hu
      exact rel_trans (le_sup _ ⟨u, hu, rfl⟩) hb
    · intro hb
      exact sup_le _ (fun _ ⟨u, hu, he⟩ ↦ he ▸ hb u hu)

/-- Projecting the ambient meet gives precisely the meet in the image carrier. -/
theorem fixed_meet_spec {ψ : D → D} (h : Kernel ψ) (S : Closed ψ → Prop)
    (b : Closed ψ) :
    b.val ⊑ ψ (inf (fun d ↦ ∃ u : Closed ψ, S u ∧ u.val = d)) ↔
      ∀ u, S u → b.val ⊑ u.val := by
  rw [← fixed_le_iff h b]
  constructor
  · intro hb u hu
    exact rel_trans hb (inf_le ⟨u, hu, rfl⟩)
  · intro hb
    exact le_inf (fun _ ⟨u, hu, he⟩ ↦ he ▸ hb u hu)

variable {G : Type u}

noncomputable def patternF (δ : G → D) (A : G → Prop) : D :=
  inf (fun d ↦ ∃ x, A x ∧ δ x = d)

def patternG (δ : G → D) (d : D) : G → Prop := fun x ↦ d ⊑ δ x

theorem pattern_galois (δ : G → D) (A : G → Prop) (d : D) :
    d ⊑ patternF δ A ↔ A ⊑ patternG δ d := by
  constructor
  · intro hd x hx
    exact rel_trans hd (inf_le ⟨x, hx, rfl⟩)
  · intro hd
    exact le_inf (fun _ ⟨x, hx, he⟩ ↦ he ▸ hd x hx)

/-- The original pattern incidence is a Galois ideal on two complete lattices. -/
noncomputable def patternContext (δ : G → D) : Context (G → Prop) D :=
  Context.ofGalois (patternF δ) (patternG δ) (pattern_galois δ)

/-- The projected Galois ideal uses fixed points, with their own complete lattice. -/
noncomputable def projectedContext (δ : G → D) {ψ : D → D} (h : Kernel ψ) :
    @Context (G → Prop) (Closed ψ) inferInstance (fixedCompleteLattice h) := by
  let _ := fixedCompleteLattice h
  exact Context.ofGalois (fun A ↦ ⟨ψ (patternF δ A), h.idem _⟩)
    (fun u ↦ patternG δ u.val)
    (fun A u ↦ (fixed_le_iff h u _).symm.trans (pattern_galois δ A u.val))

/-- The identity on objects and inclusion of projected descriptions form an infomorphism. -/
theorem projection_infomorphism (δ : G → D) {ψ : D → D} (h : Kernel ψ) :
    @IsInfomorphism (G → Prop) D (G → Prop) (Closed ψ)
      inferInstance inferInstance inferInstance (fixedCompleteLattice h)
      (patternContext δ) (projectedContext δ h) id Subtype.val := by
  intro A u
  exact Iff.rfl

/-- Taking the meet of projected descriptions in the image gives the projected original meet. -/
theorem projected_description_meet (δ : G → D) {ψ : D → D} (h : Kernel ψ)
    (A : G → Prop) (b : Closed ψ) :
    b.val ⊑ ψ (patternF δ A) ↔ ∀ x, A x → b.val ⊑ ψ (δ x) := by
  rw [← fixed_le_iff h b, pattern_galois δ A b.val]
  constructor
  · intro hb x hx
    exact (fixed_le_iff h b _).mp (hb x hx)
  · intro hb x hx
    exact (fixed_le_iff h b _).mpr (hb x hx)

end CharacterizationsChecks.PatternProjections
