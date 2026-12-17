module

public import ScaleChecks.Coequalizers

/-! # The image of the quotient is a coequalizer of bonds -/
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

/-- If a scale coequalizer is surjective, its image is a bond coequalizer.
The closed representative of a coequalizing bond coequalizes exactly. -/
theorem preserve_coeq (a b : Arrow I J) (q : Arrow J D)
    (hq : IsCoeq J a.val b.val D q.val) (onto : Function.Surjective q.val) :
    Bond.comp (toBond q) (toBond a) = Bond.comp (toBond q) (toBond b) ∧
    ∀ {Z T : Type u} [Lean.Order.CompleteLattice Z] [Lean.Order.CompleteLattice T]
      (K : Context Z T) (R : Bond J K),
      Bond.comp R (toBond a) = Bond.comp R (toBond b) →
      ∃! S : Bond D K, Bond.comp S (toBond q) = R := by
  constructor
  · rw [← toBond_comp, ← toBond_comp]
    exact congrArg toBond (Subtype.ext (funext hq.2.1))
  intro Z T _ _ K R he
  let r := forget R.representative
  have hr : toBond r = R := toBond_full R
  have he' : toBond (compose r a) = toBond (compose r b) := by
    rw [toBond_comp, toBond_comp, hr, he]
  have eq : ∀ x, r.val (a.val x) = r.val (b.val x) := by
    intro x
    have e := congrFun ((toBond_kernel ..).mp he') x
    change K.c (K.G (R.rel.F (a.val x))) = K.c (K.G (R.rel.F (b.val x))) at e
    change K.G (R.rel.F (a.val x)) = K.G (R.rel.F (b.val x))
    exact (K.GFG _).symm.trans (e.trans (K.GFG _))
  obtain ⟨k, ⟨hk, ek⟩, _⟩ := hq.2.2 K r.val r.property eq
  let s : Arrow D K := ⟨k, hk⟩
  have es : Bond.comp (toBond s) (toBond q) = R :=
    (toBond_comp s q).symm.trans ((congrArg toBond (show compose s q = r from
      Subtype.ext ek)).trans hr)
  refine ⟨toBond s, es, fun B hB ↦ ?_⟩
  let t := forget B.representative
  have ht : toBond t = B := toBond_full B
  have h : toBond (compose t q) = toBond (compose s q) := by
    rw [toBond_comp, toBond_comp, ht, hB, es]
  rw [← ht, toBond_kernel]
  funext y
  obtain ⟨x, rfl⟩ := onto y
  exact congrFun ((toBond_kernel ..).mp h) x

/-- The constructed quotient satisfies the surjectivity hypothesis. -/
theorem quotient_preserved (a b : Arrow I J) :
    let := closedCompleteLattice (reflector J a.val b.val)
    let := fiberOrder _ (label_onto J a.val b.val)
    let D := realize _ (label_onto J a.val b.val)
    let q : Arrow J D := ⟨project a.val b.val, (coequalizer J a.val b.val).1⟩
    Bond.comp (toBond q) (toBond a) = Bond.comp (toBond q) (toBond b) ∧
    ∀ {Z T : Type u} [Lean.Order.CompleteLattice Z] [Lean.Order.CompleteLattice T]
      (K : Context Z T) (R : Bond J K),
      Bond.comp R (toBond a) = Bond.comp R (toBond b) →
      ∃! S : Bond D K, Bond.comp S (toBond q) = R :=
  let := closedCompleteLattice (reflector J a.val b.val)
  let := fiberOrder _ (label_onto J a.val b.val)
  preserve_coeq a b ⟨_, (coequalizer J a.val b.val).1⟩ (coequalizer J a.val b.val)
    (project_onto a.val b.val)

end ScaleChecks
end
