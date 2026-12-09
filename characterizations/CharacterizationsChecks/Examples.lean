module

public import CharacterizationsChecks.Comparison

/-!
# The five-element example

The order, its arbitrary suprema, the context closure, and the nonmonotone map are explicit.
The residual value at p and failure of its global counit are kernel-checked statements.
-/

@[expose] public section

namespace CharacterizationsChecks

open Lean.Order Lean.Order.PartialOrder

inductive Five where
  | bot | p | q | a | top
  deriving DecidableEq

namespace Five

def le : Five → Five → Prop
  | bot, _ => True
  | _, top => True
  | p, p => True
  | p, a => True
  | q, q => True
  | q, a => True
  | a, a => True
  | _, _ => False

instance : PartialOrder Five where
  rel := le
  rel_refl := by intro x; cases x <;> trivial
  rel_trans := by intro x y z; cases x <;> cases y <;> cases z <;> simp_all [le]
  rel_antisymm := by intro x y; cases x <;> cases y <;> simp_all [le]

theorem forall_iff (P : Five → Prop) :
    (∀ x, P x) ↔ P bot ∧ P p ∧ P q ∧ P a ∧ P top := by
  constructor
  · intro h
    exact ⟨h bot, h p, h q, h a, h top⟩
  · intro ⟨h0, hp, hq, ha, h1⟩ x
    cases x <;> assumption

noncomputable def joinSet (S : Five → Prop) : Five := by
  classical
  exact if S top then top else if S a then a else
    if S p then (if S q then a else p) else if S q then q else bot

theorem joinSet_spec (S : Five → Prop) : is_sup S (joinSet S) := by
  classical
  intro b
  change le (joinSet S) b ↔ ∀ y, S y → le y b
  rw [forall_iff]
  unfold joinSet
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split)
  all_goals cases b <;> simp_all [le]

noncomputable instance : CompleteLattice Five where
  toPartialOrder := inferInstance
  has_sup S := ⟨joinSet S, joinSet_spec S⟩

theorem sup_eq_joinSet (S : Five → Prop) : Sup S = joinSet S :=
  is_sup_unique (CompleteLattice.sup_spec S) (joinSet_spec S)

def closure : Five → Five
  | top => top
  | _ => a

theorem closure_laws : Closure closure where
  extensive := by intro x; cases x <;> trivial
  mono := by intro x y; cases x <;> cases y <;> simp_all [closure, le, PartialOrder.rel]
  idem := by intro x; cases x <;> rfl

def space : ClosureSpace Five := ⟨closure, closure_laws⟩

def f : Five → Five
  | bot => a
  | p | q => bot
  | a => a
  | top => top

/-- This is the paper's two-attribute context, represented by reverse-ordered {a,top}. -/
theorem example_infomorphism : IsInfomorphism space.theta space.theta f (fun t ↦ t) := by
  intro x t
  change le x t.val.val ↔ le (f x) t.val.val
  obtain ⟨⟨t, ht⟩⟩ := t
  change closure t = t at ht
  cases t with
  | bot => cases ht
  | p => cases ht
  | q => cases ht
  | a => cases x <;> simp [f, le]
  | top => cases x <;> simp [f, le]

theorem residual_p : residual f p = a := by
  rw [residual, sup_eq_joinSet]
  classical
  simp [joinSet, f, PartialOrder.rel, le]

/-- The global residual bound fails at the nonclosed p despite existence of a companion. -/
theorem residual_counit_fails : ¬ f (residual f p) ⊑ p := by
  rw [residual_p]
  exact fun h ↦ h

theorem f_not_monotone : ¬ monotone f := by
  intro h
  have hf := h bot p (by trivial)
  exact hf

theorem inverse_fiber_p : ∀ x, f x ⊑ p ↔ x = p ∨ x = q := by
  intro x
  cases x <;> simp [f, PartialOrder.rel, le]

theorem p_not_closed : closure p ≠ p := by decide

theorem f_not_preservesJoins : ¬ PreservesJoins f := by
  intro hf
  let S := fun x ↦ x = p ∨ x = q
  have hs : Sup S = a := by
    rw [sup_eq_joinSet]
    classical
    simp [S, joinSet]
  have hi : Sup (image f S) = bot := by
    apply rel_antisymm
    · apply sup_le
      intro y ⟨x, hx, he⟩
      rcases hx with rfl | rfl
      · cases he
        trivial
      · cases he
        trivial
    · exact trivial
  have he := hf S
  rw [hs, hi] at he
  cases he

theorem residual_table (b : Five) : residual f b = closure b := by
  rw [residual, sup_eq_joinSet]
  classical
  cases b <;> simp [joinSet, f, closure, PartialOrder.rel, le]

theorem closure_companion : IsInfomorphism space.theta space.theta closure (fun t ↦ t) := by
  intro x t
  have he := space.theta.close_left x t
  rw [space.theta_c] at he
  exact he.symm

theorem same_normalizations (x : Five) :
    space.theta.c (f x) = closure x ∧ space.theta.c x = closure x ∧
      space.theta.c (closure x) = closure x := by
  simp only [space.theta_c]
  cases x <;> exact ⟨rfl, rfl, rfl⟩

theorem three_distinct_companions :
    f ≠ (fun x : Five ↦ x) ∧ f ≠ closure ∧ (fun x : Five ↦ x) ≠ closure := by
  constructor
  · intro h
    have he := congrFun h p
    cases he
  · constructor
    · intro h
      have he := congrFun h p
      cases he
    · intro h
      have he := congrFun h p
      cases he

end Five

/-- A certified alternative witness for the non-faithfulness assertion of Example 4.2. -/
theorem concept_functor_not_faithful :
    ∃ a b : Hom Five.space.theta Five.space.theta, a ≠ b ∧ Hom.map a = Hom.map b := by
  let a : Hom Five.space.theta Five.space.theta :=
    ⟨Five.f, fun t ↦ t, Five.example_infomorphism⟩
  let b := Hom.id Five.space.theta
  refine ⟨a, b, ?_, (Hom.equivalent_iff_map_eq a b).mp ?_⟩
  · intro he
    exact Five.three_distinct_companions.1 (congrArg Hom.obj he)
  · constructor
    · exact fun x ↦ (Five.same_normalizations x).1.trans (Five.same_normalizations x).2.1.symm
    · exact fun _ ↦ rfl

open scoped Std.Internal.Order

/-- A discrete closure space, without any assumption that its carrier is inhabited. -/
def discreteClosure (M : Type) : ClosureSpace (M → Prop) :=
  ⟨fun A ↦ A, ⟨fun _ ↦ rel_refl, fun _ _ h ↦ h, fun _ ↦ rfl⟩⟩

def relationImage (A : Unit → Prop) : Bool → Prop := fun _ ↦ A ()
def relationCompanion (B : Bool → Prop) : Unit → Prop := fun _ ↦ ∀ y, B y

/-- The discrete non-fullness example, as an actual infomorphism of closure-system contexts. -/
def discreteRelationHom : Hom (discreteClosure Unit).theta (discreteClosure Bool).theta where
  obj := relationImage
  attr B := ⟨⟨relationCompanion B.val.val, rfl⟩⟩
  law A B := by
    constructor
    · intro h y hy
      exact h () hy y
    · intro h x hx y
      cases x
      exact h y hx

/-- No point map induces its object component. -/
theorem discrete_not_from_point_map : ¬ ∃ f : Unit → Bool, image f = relationImage := by
  intro ⟨f, hf⟩
  let A : Unit → Prop := fun _ ↦ True
  have h0 : image f A false := by rw [hf]; trivial
  have h1 : image f A true := by rw [hf]; trivial
  obtain ⟨x, _, hx⟩ := h0
  obtain ⟨y, _, hy⟩ := h1
  cases x
  cases y
  have he := hx.symm.trans hy
  cases he

/-- The same nonsingleton object image also obstructs fullness of the ordinary powerset lift. -/
def nonPointPowersetHom :
    Hom (powersetContext (fun (_ : Unit) (_ : Unit) ↦ True))
      (powersetContext (fun (_ : Bool) (_ : Unit) ↦ True)) where
  obj := relationImage
  attr B := B
  law _ _ := ⟨fun _ _ _ _ _ ↦ True.intro, fun _ _ _ _ _ ↦ True.intro⟩

def constantTop (_ : Unit → Prop) : Unit → Prop := fun _ ↦ True

/-- The constant-top object map satisfies the raw closure inequality on the two-element context. -/
theorem constantTop_continuous (A : Unit → Prop) :
    constantTop ((discreteClosure Unit).theta.c A) ⊑
      (discreteClosure Unit).theta.c (constantTop A) := by
  simp only [ClosureSpace.theta_c]
  exact fun _ _ ↦ True.intro

/-- Nevertheless it has no companion, so continuity alone is genuinely insufficient. -/
theorem constantTop_not_completable :
    ¬ ∃ g, IsInfomorphism (discreteClosure Unit).theta (discreteClosure Unit).theta
      constantTop g := by
  intro ⟨g, h⟩
  let B : (discreteClosure Unit).Attrs := ⟨⟨fun _ ↦ False, rfl⟩⟩
  have hf := (h (fun _ ↦ False) B).mp (fun _ hf ↦ False.elim hf)
  exact hf () True.intro

namespace TotalObstruction

def total (X U : Type) [CompleteLattice X] [CompleteLattice U] : Context X U where
  incidence _ _ := True
  lower_left _ _ := True.intro
  lower_right _ _ := True.intro
  join_left _ _ _ := True.intro
  join_right _ _ _ := True.intro

abbrev T := total (Unit → Prop) (Unit → Prop)
abbrev S := total Unit Unit

theorem S_closed : (∀ x, S.c x = x) ∧ ∀ t, S.d t = t :=
  ⟨fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩

def outLow : Hom T S := ⟨fun _ ↦ (), fun _ _ ↦ False, fun _ _ ↦ Iff.rfl⟩
def outHigh : Hom T S := ⟨fun _ ↦ (), fun _ _ ↦ True, fun _ _ ↦ Iff.rfl⟩
def inLow : Hom S T := ⟨fun _ _ ↦ False, fun _ ↦ (), fun _ _ ↦ Iff.rfl⟩
def inHigh : Hom S T := ⟨fun _ _ ↦ True, fun _ ↦ (), fun _ _ ↦ Iff.rfl⟩

theorem out_distinct : outLow ≠ outHigh := by
  intro h
  have he := congrArg (fun a : Hom T S ↦ a.attr () ()) h
  exact Eq.mpr he True.intro

theorem in_distinct : inLow ≠ inHigh := by
  intro h
  have he := congrArg (fun a : Hom S T ↦ a.obj () ()) h
  exact Eq.mpr he True.intro

/-- Every concept context has a unique arrow to the one-point total context. -/
theorem to_S_unique {X U : Type} [CompleteLattice X] [CompleteLattice U]
    (I : Context X U) (hd : ∀ t, I.d t = t) (a b : Hom I S) : a = b := by
  apply Hom.ext
  · exact funext (fun _ ↦ Subsingleton.elim _ _)
  · apply funext
    intro t
    cases t
    have h12 : I.G (a.attr ()) ⊑ I.G (b.attr ()) :=
      (I.incidence_iff_le_G _ _).mp ((b.law _ ()).mpr True.intro)
    have h21 : I.G (b.attr ()) ⊑ I.G (a.attr ()) :=
      (I.incidence_iff_le_G _ _).mp ((a.law _ ()).mpr True.intro)
    exact (hd _).symm.trans ((congrArg I.F (rel_antisymm h12 h21)).trans (hd _))

/-- Dually, every concept context has a unique arrow from the one-point total context. -/
theorem from_S_unique {X U : Type} [CompleteLattice X] [CompleteLattice U]
    (I : Context X U) (hc : ∀ x, I.c x = x) (a b : Hom S I) : a = b := by
  apply Hom.ext
  · apply funext
    intro t
    cases t
    apply rel_antisymm
    · have he := (I.incidence_iff_le_G _ _).mp ((a.law () (I.F (b.obj ()))).mp True.intro)
      change a.obj () ⊑ I.c (b.obj ()) at he
      rw [hc] at he
      exact he
    · have he := (I.incidence_iff_le_G _ _).mp ((b.law () (I.F (a.obj ()))).mp True.intro)
      change b.obj () ⊑ I.c (a.obj ()) at he
      rw [hc] at he
      exact he
  · exact funext (fun _ ↦ Subsingleton.elim _ _)

theorem no_surjection_to_out {A : Type} (ha : ∀ a b : A, a = b) :
    ¬ ∃ F : A → Hom T S, ∀ b, ∃ a, F a = b := by
  intro ⟨F, hF⟩
  obtain ⟨a, ha'⟩ := hF outLow
  obtain ⟨b, hb'⟩ := hF outHigh
  exact out_distinct (ha'.symm.trans ((congrArg F (ha a b)).trans hb'))

theorem no_surjection_to_in {A : Type} (ha : ∀ a b : A, a = b) :
    ¬ ∃ F : A → Hom S T, ∀ b, ∃ a, F a = b := by
  intro ⟨F, hF⟩
  obtain ⟨a, ha'⟩ := hF inLow
  obtain ⟨b, hb'⟩ := hF inHigh
  exact in_distinct (ha'.symm.trans ((congrArg F (ha a b)).trans hb'))

/-- Example 4.4: no possible left-adjoint object can supply the required hom-set bijection. -/
theorem no_left_adjoint_hom_bijection {X U : Type} [CompleteLattice X] [CompleteLattice U]
    (I : Context X U) (hd : ∀ t, I.d t = t) :
    ¬ ∃ F : Hom I S → Hom T S, ∀ b, ∃ a, F a = b :=
  no_surjection_to_out (to_S_unique I hd)

/-- The corresponding obstruction excludes any possible right adjoint as well. -/
theorem no_right_adjoint_hom_bijection {X U : Type} [CompleteLattice X] [CompleteLattice U]
    (I : Context X U) (hc : ∀ x, I.c x = x) :
    ¬ ∃ F : Hom S I → Hom S T, ∀ b, ∃ a, F a = b :=
  no_surjection_to_in (from_S_unique I hc)

end TotalObstruction

end CharacterizationsChecks
