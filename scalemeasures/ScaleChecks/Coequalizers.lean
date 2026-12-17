module

public import ScaleChecks.Restriction
public import ScaleChecks.Comparison

/-! # Object and extent quotients and preservation of coequalizers -/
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

open Comparison BondChecks

/-- Cofork and universal property in exact functions. -/
def IsCoeq (J : Context Y V) (f g : X → Y) (D : Context E W) (q : Y → E) : Prop :=
  Scale J D q ∧ (∀ x, q (f x) = q (g x)) ∧
  ∀ {Z T : Type u} [Lean.Order.CompleteLattice Z] [Lean.Order.CompleteLattice T]
    (K : Context Z T) (h : Y → Z), Scale J K h → (∀ x, h (f x) = h (g x)) →
    ∃! k : E → Z, Scale D K k ∧ k ∘ q = h


section
omit [Lean.Order.CompleteLattice X]
/-- Closed thresholds on which the two tests agree. -/
def Stable (J : Context Y V) (f g : X → Y) (b : Y) :=
  J.c b = b ∧ ∀ x, f x ⊑ b ↔ g x ⊑ b

/-- Meet closure of the threshold family, with no inhabitedness assumption. -/
theorem stable_meet {A : Type u} (d : A → Y) (hd : ∀ a, Stable J f g (d a)) :
    Stable J f g (LimitsChecks.iInf d) := by
  refine ⟨closed_iInf J.c_closure d (fun a ↦ (hd a).1), fun x ↦ ⟨?_, ?_⟩⟩
  · exact fun h ↦ LimitsChecks.le_iInf d fun a ↦
      ((hd a).2 x).mp (rel_trans h (LimitsChecks.iInf_le d a))
  · exact fun h ↦ LimitsChecks.le_iInf d fun a ↦
      ((hd a).2 x).mpr (rel_trans h (LimitsChecks.iInf_le d a))

/-- Meet of all stable thresholds above an argument. -/
def reflect (J : Context Y V) (f g : X → Y) (b : Y) :=
  LimitsChecks.iInf (fun z : {z // Stable J f g z ∧ b ⊑ z} ↦ z.val)

/-- The reflected value lies in H. -/
theorem reflected (b : Y) : Stable J f g (reflect J f g b) :=
  stable_meet _ fun z ↦ z.property.1

/-- Unit of the reflection. -/
theorem reflect_least (b : Y) : b ⊑ reflect J f g b :=
  LimitsChecks.le_iInf _ fun z ↦ z.property.2

/-- Reflection is left adjoint to the inclusion. -/
theorem reflect_test {b : Y} (hb : Stable J f g b) (y : Y) :
    reflect J f g y ⊑ b ↔ y ⊑ b :=
  ⟨fun h ↦ rel_trans (reflect_least _) h,
   fun h ↦ LimitsChecks.iInf_le _ (⟨b, hb, h⟩ : {z // Stable J f g z ∧ y ⊑ z})⟩

/-- Fixed points are exactly the stable thresholds. -/
theorem reflect_fixed (b : Y) : reflect J f g b = b ↔ Stable J f g b :=
  ⟨fun h ↦ h ▸ reflected b,
   fun h ↦ rel_antisymm ((reflect_test h b).mpr rel_refl) (reflect_least b)⟩

/-- The extent quotient is also a closure on the original carrier. -/
theorem reflector (J : Context Y V) (f g : X → Y) : Closure (reflect J f g) where
  extensive := reflect_least
  mono a b h := (reflect_test (reflected b) a).mpr (rel_trans h (reflect_least b))
  idem b := (reflect_fixed _).mpr (reflected b)

/-- This agrees with applying the extent quotient after closure. -/
theorem reflect_close (y : Y) : reflect J f g (J.c y) = reflect J f g y :=
  rel_antisymm ((reflect_test (reflected y) _).mpr
    ((J.c_closure.le_closed_iff (reflected y).1).mpr (reflect_least y)))
    ((reflector J f g).mono _ _ (J.le_c _))

/-- Quotient generators on the object set. Lean's Quot forms the generated equivalence. -/
def Gen (f g : X → Y) (b c : Y) := ∃ x, f x = b ∧ g x = c

/-- Underlying set coequalizer. -/
def project (f g : X → Y) : Y → Quot (Gen f g) := Quot.mk _

omit [Lean.Order.CompleteLattice Y] in
/-- The quotient hits every class. -/
theorem project_onto (f g : X → Y) : Function.Surjective (project f g) :=
  fun z ↦ Quot.inductionOn z fun y ↦ ⟨y, rfl⟩

/-- The normalized values agree on each generating pair. -/
theorem reflect_pair (x : X) : reflect J f g (f x) = reflect J f g (g x) := by
  apply rel_antisymm
  · exact (reflect_test (reflected _) _).mpr (((reflected _).2 x).mpr (reflect_least _))
  · exact (reflect_test (reflected _) _).mpr (((reflected _).2 x).mp (reflect_least _))

/-- Projection from the exact object quotient onto the extent quotient. -/
def label (J : Context Y V) (f g : X → Y) : Quot (Gen f g) → Closed (reflect J f g) :=
  Quot.lift (fun y ↦ ⟨_, (reflector J f g).idem y⟩)
    (fun _ _ ⟨x, e, d⟩ ↦ by subst_vars; exact Subtype.ext (reflect_pair x))

/-- Every stable threshold comes from its own class. -/
theorem label_onto (J : Context Y V) (f g : X → Y) : Function.Surjective (label J f g) :=
  fun b ↦ ⟨project f g b.val, Subtype.ext b.property⟩

/-- Universal factorization in the realized quotient context. -/
theorem coequalizer (J : Context Y V) (f g : X → Y) :
    let := closedCompleteLattice (reflector J f g)
    let := fiberOrder _ (label_onto J f g)
    IsCoeq J f g (realize _ (label_onto J f g)) (project f g) := by
  let := closedCompleteLattice (reflector J f g)
  let := fiberOrder _ (label_onto J f g)
  refine ⟨(into_realize _ (label_onto J f g) ..).mpr ?_,
    fun x ↦ Quot.sound ⟨x, rfl, rfl⟩, ?_⟩
  · intro b
    have hb := (reflect_fixed _).mp b.property
    exact ⟨b.val, hb.1, reflect_test hb⟩
  · intro Z T _ _ K h hh e
    let k : Quot (Gen f g) → Z :=
      Quot.lift h (fun _ _ ⟨x, a, b⟩ ↦ by subst_vars; exact e x)
    refine ⟨k, ⟨(from_realize _ (label_onto J f g) ..).mpr ?_, rfl⟩, ?_⟩
    · intro c hc
      obtain ⟨b, hb, he⟩ := hh.principal c hc
      have st : Stable J f g b := ⟨hb, fun x ↦ by rw [← he, ← he, e]⟩
      refine ⟨⟨b, (reflect_fixed _).mpr st⟩, fun z ↦ ?_⟩
      obtain ⟨y, rfl⟩ := project_onto f g z
      exact (he y).trans (reflect_test st y).symm
    · intro l hl
      funext z
      obtain ⟨y, rfl⟩ := project_onto f g z
      exact congrFun hl.2 y

end
/-- Identification with the residual equalizer on closed extents. -/
theorem stable_residual (hf : Scale I J f) (hg : Scale I J g) (b : Y) :
    Stable J f g b ↔ J.c b = b ∧ residual f b = residual g b := by
  constructor
  · exact fun h ↦ ⟨h.1, sup_congr h.2⟩
  · rintro ⟨hb, e⟩
    exact ⟨hb, fun x ↦ by rw [(hf b hb).2, (hg b hb).2, e]⟩

omit [Lean.Order.CompleteLattice X] in
/-- The extent part q_L preserves joins and is onto. -/
theorem extent_quotient (J : Context Y V) (f g : X → Y) :
    let := closedCompleteLattice (reflector J f g)
    let q := fun a : Closed J.c ↦
      (⟨_, (reflector J f g).idem a.val⟩ : Closed (reflect J f g))
    PreservesJoins q ∧ Function.Surjective q := by
  let := closedCompleteLattice (reflector J f g)
  let incl := fun b : Closed (reflect J f g) ↦
    (⟨b.val, ((reflect_fixed _).mp b.property).1⟩ : Closed J.c)
  exact ⟨adjunction_preservesJoins (h := incl)
    (fun a b ↦ reflect_test ((reflect_fixed _).mp b.property) a.val),
    fun b ↦ ⟨incl b, Subtype.ext b.property⟩⟩

end ScaleChecks
end
