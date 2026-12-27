module

public import ScaleChecks.ExtentQuotient

/-! # Reductions to the two companion papers

The closed-value map is defined on every source element. Its factorization
through the source extent lattice does not change that quantifier.
-/
@[expose] public section
noncomputable section
namespace ScaleChecks
open CharacterizationsChecks LimitsChecks Lean.Order Lean.Order.PartialOrder
open scoped Std.Internal.Order
universe u
variable {X U Y V Z W : Type u}
variable [Lean.Order.CompleteLattice X] [Lean.Order.CompleteLattice U]
variable [Lean.Order.CompleteLattice Y] [Lean.Order.CompleteLattice V]
variable [Lean.Order.CompleteLattice Z] [Lean.Order.CompleteLattice W]
variable {I : Context X U} {J : Context Y V} {D : Context Z W} {f g : X → Y}

/-- Section 4.1. Testing the counit on column generators tests every extent. -/
theorem column_counit_iff (J : Context Y V) (f : X → Y) :
    (∀ v, f (residual f (J.G v)) ⊑ J.G v) ↔
      ∀ b, J.c b = b → f (residual f b) ⊑ b := by
  refine ⟨fun h b hb ↦ ?_, fun h v ↦ h _ (J.GFG v)⟩
  have eq : J.G (J.F b) = b := hb
  simpa only [eq] using h (J.F b)

/-- Section 4.2. The two counits have different closed arguments. -/
theorem component_counits {t : V → U} (a : IsInfomorphism I J f t) :
    (∀ b, J.c b = b → f (residual f b) ⊑ b) ∧
    (∀ u, I.d u = u → t (residual t u) ⊑ u) :=
  ⟨fun b hb ↦ (((both a).1 b hb).2 _).mpr rel_refl,
    fun u hu ↦ (((both a).2 u hu).2 _).mpr rel_refl⟩

/-- Sections 6.1 and 8.1. The normalized adjoint test uses target extent joins. -/
theorem normalized_scale_iff (I : Context X U) (J : Context Y V) (f : X → Y) :
    Scale I J f ↔ PreservesJoins (normalized J f) ∧
      ∀ a, normalized J f (I.c a) = normalized J f a :=
  (scale_iff_info I J f).trans (normalized_join_completion_iff I J f)

/-- Lemma 8.1. Source closure is a surjective left adjoint onto the extents. -/
theorem closure_onto_extents (I : Context X U) :
    Adjunction (closeObject I) Subtype.val ∧ PreservesJoins (closeObject I) ∧
      Function.Surjective (closeObject I) := by
  have h : Adjunction (closeObject I) Subtype.val :=
    fun _ b ↦ I.c_closure.le_closed_iff b.property
  exact ⟨h, adjunction_preservesJoins h, fun b ↦ ⟨b.val, Subtype.ext b.property⟩⟩

/-- Section 7.3. The induced bond of any lift detects precisely normalized restriction. -/
theorem induced_iff_restriction (a b : BondChecks.Info I J) :
    a.induced = b.induced ↔
      Comparison.restrictScale (Comparison.forget a) =
        Comparison.restrictScale (Comparison.forget b) := by
  rw [← Comparison.toBond_forget a, ← Comparison.toBond_forget b,
    Comparison.toBond_kernel, Comparison.restrict_kernel]

omit [Lean.Order.CompleteLattice X] in
/-- Theorem 8.8. Equality after the object quotient determines every closed value
of the mediator, even for two different classes over the same extent. -/
theorem mediator_closed_values {h : Y → Z} (hh : Scale J D h)
    (k : Quot (Gen f g) → Z) (hk : k ∘ project f g = h)
    (l : Closed (reflect J f g) → Closed D.c)
    (hl : ∀ b : Closed J.c, l (label J f g (project f g b.val)) = normalized D h b.val)
    (s : Quot (Gen f g)) : normalized D k s = l (label J f g s) := by
  obtain ⟨b, rfl⟩ := project_onto f g s
  have e := hl (closeObject J b)
  have he : label J f g (project f g (J.c b)) = label J f g (project f g b) :=
    Subtype.ext (reflect_close b)
  change l (label J f g (project f g (J.c b))) = normalized D h (J.c b) at e
  rw [he, hh.norm.2] at e
  rw [e]
  exact Subtype.ext (congrArg D.c (congrFun hk b))

end ScaleChecks
