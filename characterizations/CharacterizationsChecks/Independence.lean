module

public import CharacterizationsChecks.Examples

/-!
# Independence of the three completion conditions

The two- and three-element chain witnesses are literal finite complete lattices.
The bridge to `CompletionConditions` uses the already constructed lattice-theoretic contexts.
-/

@[expose] public section

namespace CharacterizationsChecks.Independence

open Lean.Order Lean.Order.PartialOrder

inductive Two where
  | zero | one
  deriving DecidableEq

namespace Two

def le : Two → Two → Prop
  | one, zero => False
  | _, _ => True

instance : PartialOrder Two where
  rel := le
  rel_refl := by intro x; cases x <;> trivial
  rel_trans := by intro x y z; cases x <;> cases y <;> cases z <;> simp_all [le]
  rel_antisymm := by intro x y; cases x <;> cases y <;> simp_all [le]

noncomputable def joinSet (S : Two → Prop) : Two := by
  classical
  exact if S one then one else zero

theorem joinSet_spec (S : Two → Prop) : is_sup S (joinSet S) := by
  classical
  intro b
  change le (joinSet S) b ↔ ∀ y, S y → le y b
  unfold joinSet
  split <;> cases b <;> constructor
  all_goals intro h
  all_goals first | (intro y hy; cases y <;> simp_all [le]) | simp_all [le]
  exact h one (by assumption)

noncomputable instance : CompleteLattice Two where
  toPartialOrder := inferInstance
  has_sup S := ⟨joinSet S, joinSet_spec S⟩

def discrete : ClosureSpace Two :=
  ⟨id, ⟨fun _ ↦ rel_refl, fun _ _ h ↦ h, fun _ ↦ rfl⟩⟩

def indiscrete : ClosureSpace Two :=
  ⟨fun _ ↦ one, ⟨by intro x; cases x <;> trivial,
    fun _ _ _ ↦ rel_refl, fun _ ↦ rfl⟩⟩

theorem identity_residual (b : Two) : residual id b = b := sup_principal b

theorem constant_residual (b : Two) : residual (fun _ : Two ↦ one) b = b := by
  change Sup (fun _ : Two ↦ le one b) = b
  have he : Sup (fun _ : Two ↦ le one b) = joinSet (fun _ ↦ le one b) :=
    is_sup_unique (CompleteLattice.sup_spec _) (joinSet_spec _)
  rw [he]
  classical
  cases b <;> simp [joinSet, le]

end Two

inductive Three where
  | zero | one | two
  deriving DecidableEq

namespace Three

def le : Three → Three → Prop
  | zero, _ => True
  | _, two => True
  | one, one => True
  | _, _ => False

instance : PartialOrder Three where
  rel := le
  rel_refl := by intro x; cases x <;> trivial
  rel_trans := by intro x y z; cases x <;> cases y <;> cases z <;> simp_all [le]
  rel_antisymm := by intro x y; cases x <;> cases y <;> simp_all [le]

noncomputable def joinSet (S : Three → Prop) : Three := by
  classical
  exact if S two then two else if S one then one else zero

theorem joinSet_spec (S : Three → Prop) : is_sup S (joinSet S) := by
  classical
  intro b
  change le (joinSet S) b ↔ ∀ y, S y → le y b
  unfold joinSet
  split <;> (try split) <;> cases b <;> constructor
  all_goals intro h
  all_goals first | (intro y hy; cases y <;> simp_all [le]) | simp_all [le]
  all_goals first | exact h two (by assumption) | exact h one (by assumption)

noncomputable instance : CompleteLattice Three where
  toPartialOrder := inferInstance
  has_sup S := ⟨joinSet S, joinSet_spec S⟩

def discrete : ClosureSpace Three :=
  ⟨id, ⟨fun _ ↦ rel_refl, fun _ _ h ↦ h, fun _ ↦ rfl⟩⟩

def f : Three → Three
  | one => one
  | _ => zero

theorem residual_table (b : Three) : residual f b = two := by
  apply rel_antisymm
  · cases residual f b <;> trivial
  · exact le_residual (by cases b <;> trivial)

end Three

variable {X Y : Type} [CompleteLattice X] [CompleteLattice Y]

/-- Closed target elements, rather than just named columns, give the same bound. -/
theorem theta_conditions_iff (C : ClosureSpace X) (D : ClosureSpace Y) (f : X → Y) :
    CompletionConditions C.theta D.theta f ↔
      (∀ a, f (C.c a) ⊑ D.c (f a)) ∧
      (∀ b, D.c b = b → f (residual f b) ⊑ b) ∧ monotone (fun a ↦ D.c (f a)) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa only [C.theta_c, D.theta_c] using h.continuous
    · intro b hb
      have he : D.theta.c b = b := (D.theta_c b).trans hb
      have ht := h.bound (D.theta.F b)
      change f (residual f (D.theta.c b)) ⊑ D.theta.c b at ht
      simpa only [he] using ht
    · simpa only [D.theta_c] using h.normalized_mono
  · intro ⟨hc, hb, hm⟩
    constructor
    · simpa only [C.theta_c, D.theta_c] using hc
    · intro t
      simpa only [D.theta_G] using hb t.val.val t.val.property
    · simpa only [D.theta_c] using hm

/-- The first condition fails, while the residual bound and normalized monotonicity hold. -/
theorem first_independent :
    (∀ b : Two, id (residual id b) ⊑ b) ∧ monotone (id : Two → Two) ∧
      ¬ (∀ a, id (Two.indiscrete.c a) ⊑ Two.discrete.c (id a)) := by
  refine ⟨fun b ↦ ?_, fun _ _ h ↦ h, ?_⟩
  · rw [Two.identity_residual]
    exact rel_refl
  · intro h
    exact h Two.zero

/-- The second condition fails, even though continuity and monotonicity hold. -/
theorem second_independent :
    (∀ _a : Two, Two.one ⊑ Two.discrete.c Two.one) ∧
      monotone (fun _ : Two ↦ Two.one) ∧
      ¬ (∀ b : Two, Two.discrete.c b = b → Two.one ⊑ b) := by
  refine ⟨fun _ ↦ rel_refl, fun _ _ _ ↦ rel_refl, ?_⟩
  intro h
  exact h Two.zero rfl

/-- The third condition fails, while continuity and the residual bound hold. -/
theorem third_independent :
    (∀ a, Three.f (Three.discrete.c a) ⊑ Three.discrete.c (Three.f a)) ∧
      (∀ b : Three, Three.f (residual Three.f b) ⊑ b) ∧ ¬ monotone Three.f := by
  refine ⟨fun _ ↦ rel_refl, ?_, ?_⟩
  · intro b
    rw [Three.residual_table]
    cases b <;> trivial
  · intro h
    exact h Three.one Three.two (by trivial)

end CharacterizationsChecks.Independence
