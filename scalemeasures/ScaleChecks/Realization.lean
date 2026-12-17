module

public import ScaleChecks.Basic
public import LimitsChecks.QuotientColumns
public import BondChecksRevision

/-! # Realization of a surjective family of closure fibers -/

@[expose] public section
noncomputable section
namespace ScaleChecks
open CharacterizationsChecks LimitsChecks Lean.Order Lean.Order.PartialOrder
open Lean.Order.CompleteLattice
open BondChecks.Revision BondChecks.Categorical
open scoped Std.Internal.Order
universe u v w
variable {S L : Type u} [Lean.Order.CompleteLattice L]
variable (p : S → L) (hp : Function.Surjective p)

/-- Row at an object of the realization. -/
def row (x : S) : Set L := {b | p x ⊑ b}

/-- Every intersection of rows is the row of a lift of the join. -/
theorem rows (hp : Function.Surjective p) : QuotientColumns.Intersections (row p) := by
  intro H
  obtain ⟨x, hx⟩ := hp (Sup (image p H))
  refine ⟨x, Set.ext fun b ↦ ?_⟩
  change p x ⊑ b ↔ ∀ y, H y → p y ⊑ b
  rw [hx]
  exact ⟨fun h y hy ↦ rel_trans (le_sup _ ⟨y, hy, rfl⟩) h,
    fun h ↦ sup_le _ fun _ ⟨y, hy, e⟩ ↦ e ▸ h y hy⟩

/-- The flat order within a fiber and the base order between distinct fibers. -/
@[instance_reducible] def fiberOrder (hp : Function.Surjective p) : Lean.Order.CompleteLattice S :=
  QuotientColumns.completeLattice (row p) (rows p hp)

/-- Joins in the new order project to joins, including the empty join. -/
theorem project_joins (hp : Function.Surjective p) :
    let := fiberOrder p hp
    PreservesJoins p := by
  let := fiberOrder p hp
  intro _ H
  have e := QuotientColumns.sup_column (row p) (rows p hp) H
  have he (b : L) : p (Sup H) ⊑ b ↔ ∀ y, H y → p y ⊑ b :=
    Set.ext_iff.mp e b
  exact rel_antisymm ((he _).mpr fun y hy ↦ le_sup _ ⟨y, hy, rfl⟩)
    (sup_le _ fun _ ⟨y, hy, eq⟩ ↦ eq ▸ (he _).mp rel_refl y hy)

/-- Opposite attribute lattice of the base. -/
abbrev Rev (L : Type u) [Lean.Order.CompleteLattice L] :=
  Reversed (⟨L, inferInstance⟩ : SupObject)

/-- Context with incidence given by the order comparison after projection. -/
def realize (hp : Function.Surjective p) :
    let := fiberOrder p hp
    Context S (Rev L) :=
  let := fiberOrder p hp
  Context.ofGalois (fun s ↦ (⟨p s⟩ : Rev L)) (fun t ↦ residual p t.val)
    (fun s t ↦ preservesJoins_adjunction (project_joins p hp) s t.val)

/-- The actual incidence, independent of the fiber orders. -/
theorem realized_incidence (hp : Function.Surjective p) (x : S) (b : Rev L) :
    let := fiberOrder p hp
    (realize p hp).incidence x b ↔ p x ⊑ b.val :=
  let := fiberOrder p hp
  (preservesJoins_adjunction (project_joins p hp) x b.val).symm

/-- The projection and greatest representatives give a split adjunction. -/
theorem project_top (hp : Function.Surjective p) (b : L) :
    let := fiberOrder p hp
    p (residual p b) = b := by
  let := fiberOrder p hp
  have adj := preservesJoins_adjunction (project_joins p hp)
  obtain ⟨x, rfl⟩ := hp b
  exact rel_antisymm ((adj _ _).mpr rel_refl)
    ((adjunction_mono adj).1 _ _ ((adj _ _).mp rel_refl))

/-- The closure selects the greatest object in the given fiber. -/
theorem realized_c (hp : Function.Surjective p) (x : S) :
    let := fiberOrder p hp
    (realize p hp).c x = residual p (p x) := by
  let := fiberOrder p hp
  unfold Context.c realize
  rw [Context.ofGalois_F, Context.ofGalois_G]

/-- Extents correspond bijectively and in order to the prescribed base. -/
theorem realized_extents (hp : Function.Surjective p) :
    let := fiberOrder p hp
    (∀ b, (realize p hp).c (residual p b) = residual p b) ∧
    (∀ x, (realize p hp).c x = x → residual p (p x) = x) ∧
    (∀ a b, residual p a ⊑ residual p b ↔ a ⊑ b) := by
  let := fiberOrder p hp
  refine ⟨fun b ↦ ?_, fun x hx ↦ (realized_c p hp x).symm.trans hx, fun a b ↦ ?_⟩
  · rw [realized_c, project_top p hp]
  · rw [← preservesJoins_adjunction (project_joins p hp), project_top p hp]

variable {X : Type v} {U : Type w} [Lean.Order.CompleteLattice X] [Lean.Order.CompleteLattice U]

/-- Test incoming maps using just the prescribed closed values. -/
theorem into_realize (hp : Function.Surjective p) (I : Context X U) (f : X → S) :
    let := fiberOrder p hp
    Scale I (realize p hp) f ↔ ∀ b : L, ∃ a, I.c a = a ∧ ∀ x, p (f x) ⊑ b ↔ x ⊑ a := by
  let := fiberOrder p hp
  have adj := preservesJoins_adjunction (project_joins p hp)
  constructor
  · intro h b
    obtain ⟨a, ha, e⟩ := h.principal _ ((realized_extents p hp).1 b)
    exact ⟨a, ha, fun x ↦ (adj _ _).trans (e x)⟩
  · intro h
    apply scale_of_principal
    intro y hy
    obtain ⟨a, ha, e⟩ := h (p y)
    refine ⟨a, ha, fun x ↦ ?_⟩
    have eq := (adj (f x) (p y)).symm.trans (e x)
    rwa [(realized_extents p hp).2.1 y hy] at eq

/-- Test outgoing maps by pulling ideals back along the projection. -/
theorem from_realize (hp : Function.Surjective p) (J : Context X U) (g : S → X) :
    let := fiberOrder p hp
    Scale (realize p hp) J g ↔ ∀ b, J.c b = b → ∃ a : L, ∀ x, g x ⊑ b ↔ p x ⊑ a := by
  let := fiberOrder p hp
  have adj := preservesJoins_adjunction (project_joins p hp)
  constructor
  · intro h b hb
    obtain ⟨a, ha, e⟩ := h.principal b hb
    refine ⟨p a, fun x ↦ ?_⟩
    rw [adj, (realized_extents p hp).2.1 a ha, e]
  · intro h
    apply scale_of_principal
    intro b hb
    obtain ⟨a, e⟩ := h b hb
    exact ⟨_, (realized_extents p hp).1 a, fun x ↦ (e x).trans (adj x a)⟩

end ScaleChecks
end
