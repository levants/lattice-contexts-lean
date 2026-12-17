module

public import ScaleChecks.Preservation

/-! # The separating examples in Section 8 -/

@[expose] public section
noncomputable section
namespace ScaleChecks.Finite
open CharacterizationsChecks LimitsChecks BondChecks Lean.Order Lean.Order.PartialOrder
open Comparison Comparison.Bundled Comparison.Examples
open scoped Std.Internal.Order

/-- Endomorphism of the total context with empty equalizer against the identity. -/
theorem no_agreement :
    toBond (forget reversal) = toBond (Comparison.one total) ∧ ¬ HasEq total Not id := by
  refine ⟨same_bond, ?_⟩
  rintro ⟨E, W, _, _, D, e, he⟩
  have h : ¬ e bottom ↔ e bottom := (he.2.1 bottom).to_iff
  exact (iff_not_self h.symm)

/-- All maps from the separated chain to the total context have the same bond. -/
def intoTotal (k : Prop → Prop) : Arrow axes total :=
  ⟨k, (scale_iff_info ..).mpr ⟨fun _ ↦ False, fun _ _ ↦
    ⟨fun _ ↦ trivial, fun _ ↦ (axes_incidence ..).mpr (Or.inr rfl)⟩⟩⟩

/-- Identity equalizes the two induced bonds, with the identity factorization. -/
theorem common_bond (k : Prop → Prop) :
    toBond (intoTotal k) = toBond (intoTotal id) := by
  rw [toBond_kernel]
  funext x
  exact (total_c _).trans (total_c _).symm

/-- A single agreement point above the bottom does not suffice. -/
theorem nonempty_failure : Hits axes (fun _ ↦ True) id True ∧
    ¬ HasEq axes (fun _ ↦ True) id := by
  refine ⟨⟨True, rfl, axes_c _⟩, fun h ↦ ?_⟩
  obtain ⟨a, ha, he⟩ := eq_necessary h (fun _ ↦ False) (fun _ e ↦ e.elim)
  rw [axes_c, axes_c] at he
  have hh : (bottom : Prop) ⊑ False := bottom_le False
  exact hh (he.mp (ha.mp trivial))

/-- The constant bottom case has an exact equalizer with one object. -/
theorem bottom_case : HasEq axes (fun _ ↦ False) id ∧
    ∀ a : Agree (fun _ : Prop ↦ False) id, a.val = False := by
  have amb : Ambient (fun _ : Prop ↦ False) id :=
    fun S hs ↦ propext ⟨False.elim, Lean.Order.sup_le S (fun a ha ↦ (hs a ha).mpr)⟩
  let M := sub amb
  exact ⟨⟨M.Carrier, Prop, inferInstance, inferInstance, cut axes amb,
    Subtype.val, restricted_equalizer axes amb⟩, fun a ↦ a.property.symm⟩

/-- Even the identity bond has no factorization through the image of this equalizer. -/
theorem failure_of_preservation {E W : Type} [Lean.Order.CompleteLattice E]
    [Lean.Order.CompleteLattice W] {D : Context E W} (e : Arrow D axes)
    (he : IsEq axes (fun _ ↦ False) id D e.val) :
    ¬ ∃ R : Bond axes D, Bond.comp (toBond e) R = Bond.id axes := by
  rintro ⟨R, h⟩
  let r := forget R.representative
  have eq : toBond (compose e r) = toBond (Comparison.one axes) := by
    rw [toBond_comp, toBond_one, show toBond r = R from toBond_full R, h]
  have v : axes.c (e.val (r.val True)) = axes.c True :=
    congrFun ((toBond_kernel ..).mp eq) True
  rw [axes_c, axes_c] at v
  exact ((he.2.1 (r.val True)).trans v).mpr trivial

/-- The diamond is the powerset of two points. -/
abbrev Diamond := Bool → Prop

/-- The canonical order context has identity closures. -/
def diamond := BondChecks.Categorical.orderConcept
  (⟨Diamond, inferInstance⟩ : BondChecks.Revision.SupObject)

/-- Each axis is a complete join map out of the two-element chain. -/
def axis (i : Bool) (p : Prop) : Diamond := fun j ↦ i = j ∧ p

/-- Evaluation at i is right adjoint to the axis. -/
theorem axis_adj (i : Bool) : Adjunction (axis i) (fun b ↦ b i) := by
  intro p b
  change (∀ j, i = j ∧ p → b j) ↔ (p → b i)
  exact ⟨fun h hp ↦ h i ⟨rfl, hp⟩, fun h _ ⟨e, hp⟩ ↦ e ▸ h hp⟩

/-- Both legs of the displayed parallel pair. -/
theorem axis_scale (i : Bool) : PreservesJoins (axis i) ∧ Scale axes diamond (axis i) :=
  ⟨adjunction_preservesJoins (axis_adj i), scale_of_principal
    fun b _ ↦ ⟨b i, axes_c _, fun p ↦ axis_adj i p b⟩⟩

/-- A stable extent contains either both points or neither point. -/
theorem two_thresholds (b : Diamond) :
    Stable diamond (axis false) (axis true) b ↔ b = (fun _ ↦ False) ∨ b = (fun _ ↦ True) := by
  have hc : diamond.c b = b := BondChecks.Categorical.orderConcept_c _ _
  rw [Stable, and_iff_right hc]
  simp only [axis_adj false _ b, axis_adj true _ b]
  constructor
  · intro h
    have e : b false = b true := by
      have hh : (True → b false) ↔ (True → b true) := h True
      exact propext (by simpa using hh)
    rcases two_values (b true) with hs | hs
    · left; funext i; cases i <;> simp [e, hs]
    · right; funext i; cases i <;> simp [e, hs]
  · rintro (rfl | rfl) <;> exact fun _ ↦ Iff.rfl

open BondChecks.Three Classical

/-- The three exact classes, in their chain order. -/
def code (b : Diamond) : Three := by
  classical
  exact if b false then (if b true then hi else mid) else if b true then mid else lo

/-- Representatives of the three classes. -/
def rep : Three → Diamond
  | lo => fun _ ↦ False
  | mid => axis false True
  | hi => fun _ ↦ True

/-- The quotient is onto the three-element set. -/
theorem codes (t : Three) : code (rep t) = t := by
  cases t <;> simp [rep, code, axis]

/-- Enumeration with both middle representatives retained. -/
theorem four (b : Diamond) :
    b = rep lo ∨ b = axis false True ∨ b = axis true True ∨ b = rep hi := by
  rcases two_values (b false) with h | h <;> rcases two_values (b true) with k | k
  · left; funext i; cases i <;> assumption
  · right; right; left; funext i; cases i <;> simp [axis, h, k]
  · right; left; funext i; cases i <;> simp [axis, h, k]
  · right; right; right; funext i; cases i <;> assumption

/-- The middle classes coincide already in the generated set quotient. -/
theorem collapse (b : Diamond) : project (axis false) (axis true) (rep (code b)) =
    project (axis false) (axis true) b := by
  rcases four b with rfl | rfl | rfl | rfl
  · rw [codes]
  · change project _ _ (rep (code (rep mid))) = _
    rw [codes]; rfl
  · rw [show code (axis true True) = mid by simp [code, axis]]
    exact Quot.sound ⟨True, rfl, rfl⟩
  · rw [codes]

/-- No further classes are identified. -/
theorem code_pair (p : Prop) : code (axis false p) = code (axis true p) := by
  rcases two_values p with rfl | rfl <;> simp [code, axis]

/-- A chain realization with exactly two closed elements. -/
def chainCtx : Context Three Prop :=
  Context.ofGalois (fun t ↦ t = lo) (fun p ↦ by classical exact if p then lo else hi)
    (by
      intro a p
      rcases two_values p with rfl | rfl <;> cases a <;>
        simp [PartialOrder.rel, Three.le])

/-- Closure fixes the endpoints and sends the middle element to the top. -/
theorem close_code (t : Three) : chainCtx.c t = (if t = lo then lo else hi) := by
  unfold Context.c chainCtx
  rw [Context.ofGalois_F, Context.ofGalois_G]
  cases t <;> simp

/-- The quotient detects the lower endpoint by the empty subset. -/
theorem code_zero (b : Diamond) : code b ⊑ lo ↔ b ⊑ rep lo := by
  rcases four b with rfl | rfl | rfl | rfl <;>
    simp [code, rep, axis, PartialOrder.rel, Three.le, Bool.forall_bool]

/-- Exact, not just normalized, coequalization on the chain. -/
theorem diamond_coeq : IsCoeq diamond (axis false) (axis true) chainCtx code := by
  refine ⟨scale_of_principal ?_, code_pair, ?_⟩
  · intro t ht
    rw [close_code] at ht
    cases t
    · exact ⟨rep lo, BondChecks.Categorical.orderConcept_c _ _, code_zero⟩
    · simp at ht
    · refine ⟨rep hi, BondChecks.Categorical.orderConcept_c _ _, fun b ↦ ?_⟩
      exact iff_of_true (by cases code b <;> trivial) (fun _ _ ↦ trivial)
  · intro Z T _ _ K h hh e
    let k := h ∘ rep
    have ek : k ∘ code = h := funext fun b ↦
      congrArg (Quot.lift h (r := Gen (axis false) (axis true))
        (fun _ _ ⟨p, l, r⟩ ↦ by subst_vars; exact e p)) (collapse b)
    refine ⟨k, ⟨scale_of_principal ?_, ek⟩, fun l hl ↦ funext fun t ↦ ?_⟩
    · intro c hc
      obtain ⟨d, hd, he⟩ := hh.principal c hc
      have st : Stable diamond (axis false) (axis true) d :=
        ⟨hd, fun p ↦ by rw [← he, ← he, e]⟩
      rcases (two_thresholds d).mp st with rfl | rfl
      · refine ⟨lo, by simp [close_code], fun t ↦ (he (rep t)).trans ?_⟩
        exact (code_zero (rep t)).symm.trans (by rw [codes])
      · exact ⟨hi, by simp [close_code], fun t ↦ iff_of_true
          ((he _).mpr (fun _ _ ↦ trivial)) (by cases t <;> trivial)⟩
    · exact (congrArg l (codes t)).symm.trans (congrFun hl.2 (rep t))

/-- Sending both atoms to the middle breaks join preservation. -/
theorem code_not_joins : ¬ PreservesJoins code := by
  intro h
  have m := preservesJoins_adjunction h
  have r : rep hi ⊑ residual code mid := by
    intro i _
    exact ((m (axis i True) mid).mp (by cases i <;> simp [code, axis, PartialOrder.rel, Three.le]))
      i ⟨rfl, trivial⟩
  have le := (m (rep hi) mid).mpr r
  rw [codes] at le
  exact le

end ScaleChecks.Finite
end
