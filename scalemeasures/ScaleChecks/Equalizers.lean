module

public import ScaleChecks.Realization
public import ScaleChecks.Products

/-! # Exact equalizers, including the inherited-order special case -/

@[expose] public section
noncomputable section
namespace ScaleChecks
open CharacterizationsChecks LimitsChecks Lean.Order Lean.Order.PartialOrder
open Lean.Order.CompleteLattice
open scoped Std.Internal.Order
universe u
variable {X U Y V E W Z T : Type u}
variable [Lean.Order.CompleteLattice X] [Lean.Order.CompleteLattice U]
variable [Lean.Order.CompleteLattice Y] [Lean.Order.CompleteLattice V]
variable [Lean.Order.CompleteLattice E] [Lean.Order.CompleteLattice W]
variable [Lean.Order.CompleteLattice Z] [Lean.Order.CompleteLattice T]
variable {I : Context X U} {J : Context Y V} {D : Context E W} {K : Context Z T}
variable {f g : X → Y}

open Coproduct

/-- Closed factorization, with uniqueness of the normalized map. -/
theorem factorization (I : Context X U) (J : Context Y V) (f : X → Y) :
    Scale I J f ↔ ∃! h : Closed I.c → Closed J.c,
      PreservesJoins h ∧ ∀ a, normalized J f a = h (closeObject I a) := by
  constructor
  · intro hf
    let h := fun a : Closed I.c ↦ normalized J f a.val
    let r := fun b : Closed J.c ↦
      (⟨residual f b.val, (hf _ b.property).1⟩ : Closed I.c)
    have adj : Adjunction h r := fun a b ↦
      (normalized_le_iff J f _ b).trans ((hf _ b.property).2 a.val)
    refine ⟨h, ⟨adjunction_preservesJoins adj, fun a ↦ (hf.norm.2 a).symm⟩, ?_⟩
    intro k hk
    funext a
    have e : closeObject I a.val = a := Subtype.ext a.property
    exact (congrArg k e.symm).trans (hk.2 a.val).symm
  · rintro ⟨h, ⟨hj, he⟩, _⟩
    apply scale_of_principal
    intro b hb
    let c : Closed J.c := ⟨b, hb⟩
    let a := residual h c
    refine ⟨a.val, a.property, fun x ↦ ?_⟩
    rw [← normalized_le_iff J f x c, he, preservesJoins_adjunction hj]
    exact I.c_closure.le_closed_iff a.property

omit [Lean.Order.CompleteLattice Y]
/-- The universal property refers to exact functions throughout. -/
def IsEq (I : Context X U) (f g : X → Y) (D : Context E W) (e : E → X) : Prop :=
  Scale D I e ∧ (∀ a, f (e a) = g (e a)) ∧
  ∀ {Z T : Type u} [Lean.Order.CompleteLattice Z] [Lean.Order.CompleteLattice T]
    (K : Context Z T) (h : Z → X), Scale K I h → (∀ z, f (h z) = g (h z)) →
    ∃! k : Z → E, Scale K D k ∧ e ∘ k = h

/-- Existence allows every possible choice of context and arrow. -/
def HasEq (I : Context X U) (f g : X → Y) : Prop :=
  ∃ (E W : Type u) (_ : Lean.Order.CompleteLattice E) (_ : Lean.Order.CompleteLattice W)
    (D : Context E W) (e : E → X), IsEq I f g D e

/-- Exact agreement and its image under source closure. -/
abbrev Agree (f g : X → Y) := {a // f a = g a}

/-- The set H in the criterion, viewed inside the ambient lattice. -/
def Hits (I : Context X U) (f g : X → Y) (b : X) := ∃ a, f a = g a ∧ I.c a = b

/-- Computation of extent joins by closing arbitrary ambient joins. -/
def Condition (I : Context X U) (f g : X → Y) :=
  ∀ S : X → Prop, (∀ b, S b → Hits I f g b) → Hits I f g (I.c (Sup S))

/-- Point probe with a prescribed value over the bottom extent. -/
theorem probe (a b : X) (ha : a ⊑ I.c bottom) :
    ∃ h : Bit.{u} → X, Scale separated I h ∧ (∀ z, h z = a ∨ h z = b) ∧
      h (fun _ ↦ True) = b := by
  classical
  let h := fun z : Bit.{u} ↦ if z PUnit.unit then b else a
  refine ⟨h, scale_of_principal ?_, fun z ↦ by unfold h; split <;> simp, ite_eq_left trivial⟩
  intro c hc
  have ac := rel_trans ha ((I.c_closure.le_closed_iff hc).mpr (bottom_le _))
  refine ⟨fun _ ↦ b ⊑ c, separated_c _, fun z ↦ ?_⟩
  change h z ⊑ c ↔ ∀ i, z i → b ⊑ c
  unfold h
  split
  · rename_i hz
    exact ⟨fun hb _ _ ↦ hb, fun he ↦ he _ hz⟩
  · rename_i hz
    exact ⟨fun _ i hi ↦ (hz (Subsingleton.elim i PUnit.unit ▸ hi)).elim, fun _ ↦ ac⟩

/-- Every agreement point must occur in any exact equalizer. -/
theorem eq_onto {e : E → X} (he : IsEq I f g D e) {a : X} (ha : f a = g a) :
    ∃ x, e x = a := by
  have low := ((he.1 _ (I.c_closure.idem bottom)).2 bottom).mpr (bottom_le _)
  obtain ⟨h, hs, hr, ht⟩ := probe (I := I) (e bottom) a low
  obtain ⟨k, hk, _⟩ := he.2.2 separated h hs (fun z ↦ by
    rcases hr z with eq | eq <;> rw [eq]
    · exact he.2.1 _
    · exact ha)
  exact ⟨_, (congrFun hk.2 _).trans ht⟩

/-- The image of the equalizer on closed values contains all its extent joins. -/
theorem eq_necessary (h : HasEq I f g) : Condition I f g := by
  obtain ⟨E, W, _, _, D, e, he⟩ := h
  intro S hs
  let H := fun x ↦ S (I.c (e x))
  refine ⟨e (Sup H), he.2.1 _, rel_antisymm ?_ ?_⟩
  · apply (I.c_closure.le_closed_iff (I.c_closure.idem _)).mpr
    apply ((he.1 _ (I.c_closure.idem _)).2 _).mpr
    apply Lean.Order.sup_le
    intro x hx
    exact ((he.1 _ (I.c_closure.idem _)).2 x).mp
      (rel_trans (I.le_c _) (rel_trans (le_sup S hx) (I.le_c _)))
  · apply (I.c_closure.le_closed_iff (I.c_closure.idem _)).mpr
    apply Lean.Order.sup_le
    intro b hb
    obtain ⟨a, ha, rfl⟩ := hs b hb
    obtain ⟨x, rfl⟩ := eq_onto he ha
    exact (three .. |>.mp he.1).2.2 _ _ (le_sup H hb)

/-- Join-closed carrier of the realization. -/
def base (I : Context X U) (f g : X → Y) (h : Condition I f g) : JoinClosed I.c :=
  ⟨I.c_closure, Hits I f g, fun _ ⟨_, _, e⟩ ↦ e ▸ I.c_closure.idem _, h⟩

/-- Projection from agreement points to their closures. -/
def ep (I : Context X U) (f g : X → Y) (h : Condition I f g)
    (a : Agree f g) : (base I f g h).Carrier :=
  ⟨I.c a.val, a.val, a.property, rfl⟩

/-- Every element of H comes from an agreement point. -/
theorem ep_onto (h : Condition I f g) : Function.Surjective (ep I f g h) := by
  rintro ⟨_, a, ha, rfl⟩
  exact ⟨⟨a, ha⟩, rfl⟩

/-- Universal inclusion for a context on agreement points. -/
theorem by_inclusion {W : Type u} [Lean.Order.CompleteLattice W]
    [Lean.Order.CompleteLattice (Agree f g)] (R : Context (Agree f g) W)
    (he : Scale R I Subtype.val)
    (hk : ∀ {Z T : Type u} [Lean.Order.CompleteLattice Z] [Lean.Order.CompleteLattice T]
      (K : Context Z T) (k : Z → Agree f g), Scale K I (Subtype.val ∘ k) → Scale K R k) :
    IsEq I f g R Subtype.val := by
  refine ⟨he, fun a ↦ a.property, ?_⟩
  intro Z T _ _ K a h ha
  exact ⟨fun x ↦ ⟨a x, ha x⟩, ⟨hk K _ h, rfl⟩, fun k e ↦
    funext fun x ↦ Subtype.ext (congrFun e.2 x)⟩

/-- Exact equalizer on the realized agreement set, without inherited-order assumptions. -/
theorem eq_realized (h : Condition I f g) :
    let := fiberOrder _ (ep_onto h)
    IsEq I f g (realize _ (ep_onto h)) Subtype.val := by
  let := fiberOrder _ (ep_onto h)
  apply by_inclusion
  · apply (from_realize _ (ep_onto h) ..).mpr
    intro b hb
    let M := base I f g h
    let v := fun a : M.Carrier ↦ a.val
    let d := Sup (fun a : M.Carrier ↦ v a ⊑ b)
    have hd : d.val ⊑ b := by
      unfold d
      rw [M.sup_val]
      exact (I.c_closure.le_closed_iff hb).mpr (sup_le _ fun _ ⟨_, ha, e⟩ ↦ e ▸ ha)
    refine ⟨d, fun x ↦ ⟨fun hx ↦ le_sup _ ((I.c_closure.le_closed_iff hb).mpr hx), ?_⟩⟩
    exact fun hx ↦ rel_trans (I.le_c x.val) (rel_trans hx hd)
  · intro Z T _ _ K k hk
    apply (into_realize _ (ep_onto h) ..).mpr
    intro b
    obtain ⟨a, ha, e⟩ := hk.principal b.val ((base I f g h).fixed b.val b.property)
    exact ⟨a, ha, fun z ↦ (I.c_closure.le_closed_iff
      ((base I f g h).fixed b.val b.property)).trans (e z)⟩

/-- Both directions of the exact criterion, including the empty family. -/
theorem equalizer_iff (I : Context X U) (f g : X → Y) :
    HasEq I f g ↔ Condition I f g :=
  ⟨eq_necessary, fun h ↦ ⟨_, _, fiberOrder _ (ep_onto h), _, _, _, eq_realized h⟩⟩

end ScaleChecks
end
