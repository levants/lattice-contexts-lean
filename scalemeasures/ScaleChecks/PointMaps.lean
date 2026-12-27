module

public import ScaleChecks.Chain

/-! # Direct images on powersets and closed sets of the quotient -/
@[expose] public section
noncomputable section
namespace ScaleChecks.PointMaps
open CharacterizationsChecks BondChecks Lean.Order Lean.Order.PartialOrder
open scoped Std.Internal.Order
open ScaleChecks.Chain

/-- A point map is detected by singleton images and arbitrary unions. -/
theorem direct_iff {X : Type*} {Y : Type*} (r : (X → Prop) → Y → Prop) :
    (∃ f : X → Y, r = image f) ↔ PreservesJoins r ∧ ∀ x, ∃ y, r (atom x) = atom y := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨image_preservesJoins f, fun x ↦ ⟨f x, map_atom f x⟩⟩
  · rintro ⟨hr, ha⟩
    let f := fun x ↦ (ha x).choose
    exact ⟨f, determined hr (image_preservesJoins f) fun x ↦
      (ha x).choose_spec.trans (map_atom f x).symm⟩

/-- Classical context on two points with one empty column. -/
def emptyColumn (_ : Bool) (_ : Unit) : Prop := False

/-- The closure of any inhabited subset is the entire set. -/
theorem closure (A : Bool → Prop) (x : Bool) :
    (power emptyColumn).c A x ↔ ∃ a, A a := by
  rw [raw_c]
  constructor
  · intro h
    by_contra hn
    exact h () fun a ha ↦ hn ⟨a, ha⟩
  · exact fun ⟨a, ha⟩ _ hu ↦ hu a ha

/-- Both the empty and full subsets are fixed, and there are no others. -/
theorem extents (A : Bool → Prop) : (power emptyColumn).c A = A ↔
    A = (fun _ ↦ False) ∨ A = (fun _ ↦ True) := by
  constructor
  · intro h
    by_cases e : ∃ a, A a
    · exact Or.inr (funext fun x ↦ propext ⟨fun _ ↦ trivial,
        fun _ ↦ (congrFun h x).mp ((closure A x).mpr e)⟩)
    · exact Or.inl (funext fun x ↦ propext ⟨fun hx ↦ e ⟨x, hx⟩, False.elim⟩)
  · rintro (rfl | rfl)
    · exact funext fun x ↦ propext ((closure _ x).trans
        ⟨fun ⟨_, h⟩ ↦ h, False.elim⟩)
    · exact funext fun x ↦ propext ⟨fun _ ↦ trivial, fun _ ↦ (closure _ x).mpr ⟨x, trivial⟩⟩

/-- Retain the first point when both are present. -/
def pick (A : Bool → Prop) (x : Bool) : Prop := A x ∧ (x = false ∨ ¬A false)

/-- Empty sets and singleton images look exactly like the identity. -/
theorem small : pick (fun _ ↦ False) = (fun _ ↦ False) ∧ ∀ b, pick (atom b) = atom b := by
  constructor
  · exact funext fun _ ↦ propext ⟨And.left, False.elim⟩
  intro b
  funext x
  cases x <;> cases b <;> simp [pick, atom]

/-- The binary union of the two singleton images differs from the full-set image. -/
theorem full : pick (fun _ ↦ True) = atom false ∧ pick ≠ id := by
  have h : pick (fun _ ↦ True) = atom false := by
    funext x
    simp [pick, atom]
  exact ⟨h, fun e ↦ (show true ≠ false by decide) ((congrFun
    (h.symm.trans (congrFun e (fun _ ↦ True))) true).mpr trivial)⟩

/-- Closing the selected image gives exactly the same value as closing the input. -/
theorem same (A : Bool → Prop) : (power emptyColumn).c (pick A) = (power emptyColumn).c A := by
  funext x
  apply propext
  rw [closure, closure]
  constructor
  · exact fun ⟨a, ha⟩ ↦ ⟨a, ha.1⟩
  · rintro ⟨a, ha⟩
    by_cases h : A false
    · exact ⟨false, h, Or.inl rfl⟩
    · exact ⟨a, ha, Or.inr h⟩

/-- A genuine scale measure, including the underlying classical interpretation. -/
theorem scale :
    let I := power emptyColumn
    Scale I I pick ∧ Classical.PointScale I.incidence I.incidence pick ∧
      ∃ t, IsInfomorphism I I pick t := by
  intro I
  have h : Scale I I pick := by
    apply (normalized_scale_iff I I pick).mpr
    have e : normalized I pick = normalized I id := funext fun A ↦ Subtype.ext (same A)
    rw [e]
    exact (scale_id I).norm
  exact ⟨h, (underlying I I pick).mp h, (scale_iff_info I I pick).mp h⟩

/-- On the two extents, the residual is the identity. -/
theorem residual_fixed (A : Bool → Prop) (ha : (power emptyColumn).c A = A) :
    residual pick A = A := by
  apply residual_principal
  intro S
  rw [← (power emptyColumn).c_closure.le_closed_iff ha, same,
    (power emptyColumn).c_closure.le_closed_iff ha]

/-- No point map on the original two points lifts to this arrow. -/
theorem not_direct : ¬ PreservesJoins pick ∧ ¬∃ f : Bool → Bool, pick = image f := by
  have h : ¬ PreservesJoins pick := by
    intro hp
    apply full.2
    exact determined hp (adjunction_preservesJoins (h := id) (fun _ _ ↦ Iff.rfl)) small.2
  exact ⟨h, fun e ↦ h ((direct_iff pick).mp e).1⟩

universe u
variable {X Y V : Type u} [Lean.Order.CompleteLattice Y] [Lean.Order.CompleteLattice V]
variable {J : Context Y V} {f g : X → Y}

/-- Section 8.5. A closed principal ideal descends precisely at a stable threshold. -/
theorem descends {b : Y} (hb : J.c b = b) :
    (∃ D : Quot (Gen f g) → Prop, ∀ y, D (project f g y) ↔ y ⊑ b) ↔ Stable J f g b := by
  constructor
  · rintro ⟨D, e⟩
    refine ⟨hb, fun x ↦ ?_⟩
    have h : project f g (f x) = project f g (g x) := Quot.sound ⟨x, rfl, rfl⟩
    rw [← e, ← e, h]
  · intro h
    exact ⟨fun z ↦ (label J f g z).val ⊑ b, reflect_test h⟩

/-- Every closed quotient set is the least closed set containing one point. -/
theorem generic {D : Quot (Gen f g) → Prop} {b : Y} (e : ∀ y, D (project f g y) ↔ y ⊑ b) :
    D (project f g b) ∧ ∀ (E : Quot (Gen f g) → Prop) (a : Y),
      (∀ y, E (project f g y) ↔ y ⊑ a) → E (project f g b) → ∀ z, D z → E z := by
  refine ⟨(e _).mpr rel_refl, fun E a he hb z ↦ ?_⟩
  obtain ⟨y, rfl⟩ := project_onto f g z
  exact fun h ↦ (he y).mpr (rel_trans ((e y).mp h) ((he b).mp hb))

end ScaleChecks.PointMaps
