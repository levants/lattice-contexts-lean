module

public import ScaleChecks.Reductions

/-!
# Restricted equalizers with inherited order

For Corollary 8.5 an embedding represents the inclusion of the agreement
set with its own complete lattice order. Only the closures of joins must
agree. The last example separates this condition from ambient join closure.
-/
@[expose] public section
noncomputable section
namespace ScaleChecks.Inherited
open CharacterizationsChecks Lean.Order Lean.Order.PartialOrder
open scoped Std.Internal.Order

universe u
variable {X U M Y : Type u}
variable [Lean.Order.CompleteLattice X] [Lean.Order.CompleteLattice U]
variable [Lean.Order.CompleteLattice M]
variable {I : Context X U} {j : M → X} {f g : X → Y}

/-- Inherited order on a complete carrier represented by an embedding. -/
def Inherits (j : M → X) : Prop := ∀ a b, j a ⊑ j b ↔ a ⊑ b

/-- Compare the internal and ambient joins only after closure. -/
def Compatible (I : Context X U) (j : M → X) : Prop :=
  ∀ S, I.c (j (Sup S)) = I.c (Sup (image j S))

/-- The criterion in terms of derivations from the companion paper. -/
theorem criterion_F (I : Context X U) (j : M → X) :
    Compatible I j ↔ ∀ S, I.F (j (Sup S)) = I.F (Sup (image j S)) := by
  constructor
  · intro h S
    exact (I.FGF _).symm.trans ((congrArg I.F (h S)).trans (I.FGF _))
  · exact fun h S ↦ congrArg I.G (h S)

/-- The restricted relation, with the entire original attribute lattice. -/
def restriction (hj : Inherits j) (h : Compatible I j) : Context M U where
  incidence a t := I.incidence (j a) t
  lower_left e := I.lower_left ((hj _ _).mpr e)
  lower_right := I.lower_right
  join_left S t hs := by
    rw [I.incidence_iff_le_F, (criterion_F I j).mp h S, ← I.incidence_iff_le_F]
    exact I.join_left _ t fun _ ⟨a, ha, e⟩ ↦ e ▸ hs a ha
  join_right a S hs := I.join_right (j a) S hs

/-- Necessity, even for the empty predicate. -/
theorem necessary (hj : Inherits j) (R : Context M U)
    (hr : ∀ a t, R.incidence a t ↔ I.incidence (j a) t) : Compatible I j := by
  intro S
  apply rel_antisymm
  · apply (I.c_closure.le_closed_iff (I.c_closure.idem _)).mpr
    apply (I.incidence_iff_le_G ..).mp
    apply (hr _ _).mp
    apply R.join_left
    intro a ha
    apply (hr _ _).mpr
    apply (I.incidence_iff_le_G ..).mpr
    exact rel_trans (le_sup (image j S) ⟨a, ha, rfl⟩) (I.le_c _)
  · apply I.c_closure.mono
    exact Lean.Order.sup_le _ fun _ ⟨a, ha, e⟩ ↦ e ▸ (hj _ _).mpr (le_sup S ha)

/-- Exactly the inherited restrictions that are contexts. -/
theorem context_iff (I : Context X U) (hj : Inherits j) :
    (∃ R : Context M U, ∀ a t, R.incidence a t ↔ I.incidence (j a) t) ↔
      Compatible I j :=
  ⟨fun ⟨R, hr⟩ ↦ necessary hj R hr, fun h ↦ ⟨restriction hj h, fun _ _ ↦ Iff.rfl⟩⟩

/-- Ambient join preservation implies the compatibility test. -/
theorem of_preserves (I : Context X U) (hj : PreservesJoins j) :
    Compatible I j := fun S ↦ congrArg I.c (hj S)

/-- The restricted derivations and closure. The residual uses the internal supremum. -/
theorem formulas (hj : Inherits j) (h : Compatible I j) :
    let R := restriction hj h
    R.F = I.F ∘ j ∧ R.G = residual j ∘ I.G ∧ R.c = residual j ∘ I.c ∘ j := by
  have e : (restriction hj h).G = residual j ∘ I.G :=
    funext fun t ↦ sup_congr fun x ↦ I.incidence_iff_le_G (j x) t
  exact ⟨rfl, e, funext fun x ↦ congrFun e (I.F (j x))⟩

/-- Every restricted extent is obtained by applying the residual to an old extent. -/
theorem extents (hj : Inherits j) (h : Compatible I j) (a : M) :
    (restriction hj h).c a = a ↔ ∃ b, I.c b = b ∧ residual j b = a := by
  have inc : Scale (restriction hj h) I j :=
    (scale_iff_info ..).mpr ⟨id, fun _ _ ↦ Iff.rfl⟩
  constructor
  · intro ha
    exact ⟨I.c (j a), I.c_closure.idem _, (congrFun (formulas hj h).2.2 a).symm.trans ha⟩
  · rintro ⟨b, hb, rfl⟩
    exact (inc b hb).1

/-- At a source extent the restricted column has a greatest element. -/
theorem greatest (hj : Inherits j) (h : Compatible I j) {b : X} (hb : I.c b = b) :
    j (residual j b) ⊑ b ∧ ∀ a, j a ⊑ b ↔ a ⊑ residual j b := by
  have inc : Scale (restriction hj h) I j :=
    (scale_iff_info ..).mpr ⟨id, fun _ _ ↦ Iff.rfl⟩
  exact ⟨((inc b hb).2 _).mpr rel_refl, (inc b hb).2⟩

/-- The residual of any mediator at r(C) is the original residual at C. -/
theorem factor_residual {Z T : Type u}
    [Lean.Order.CompleteLattice Z] [Lean.Order.CompleteLattice T]
    {K : Context Z T} {a : Z → X} {k : Z → M}
    (hj : Inherits j) (h : Compatible I j) (hk : Scale K (restriction hj h) k)
    (e : j ∘ k = a) {b : X} (hb : I.c b = b) :
    residual k (residual j b) = residual a b := by
  have inc : Scale (restriction hj h) I j :=
    (scale_iff_info ..).mpr ⟨id, fun _ _ ↦ Iff.rfl⟩
  rw [← e, chain_residual inc hk b hb]

/-- An exact equalizer, with the agreement points represented once each by j. -/
theorem equalizer (hj : Inherits j) (h : Compatible I j)
    (hm : ∀ x, f x = g x ↔ ∃ a, j a = x) :
    IsEq I f g (restriction hj h) j := by
  have inj : Function.Injective j := by
    intro a b e
    exact rel_antisymm ((hj _ _).mp (by rw [e]))
      ((hj _ _).mp (by rw [e]))
  refine ⟨(scale_iff_info ..).mpr ⟨id, fun _ _ ↦ Iff.rfl⟩,
    fun a ↦ (hm _).mpr ⟨a, rfl⟩, ?_⟩
  intro Z T _ _ K a ha e
  choose k hk using fun z ↦ (hm _).mp (e z)
  refine ⟨k, ⟨?_, funext hk⟩, fun l hl ↦ funext fun z ↦
    inj ((congrFun hl.2 z).trans (hk z).symm)⟩
  obtain ⟨t, ht⟩ := (scale_iff_info ..).mp ha
  exact (scale_iff_info ..).mpr ⟨t, fun z v ↦ (ht z v).trans (by
    change I.incidence (a z) v ↔ I.incidence (j (k z)) v
    rw [hk])⟩

/-- Corollary 8.5, in both directions: retaining all attributes and the order. -/
theorem equalizer_iff (I : Context X U) (hj : Inherits j)
    (hm : ∀ x, f x = g x ↔ ∃ a, j a = x) :
    (∃ R : Context M U, (∀ a t, R.incidence a t ↔ I.incidence (j a) t) ∧ IsEq I f g R j) ↔
      Compatible I j :=
  ⟨fun ⟨R, hr, _⟩ ↦ necessary hj R hr, fun h ↦
    ⟨restriction hj h, fun _ _ ↦ Iff.rfl, equalizer hj h hm⟩⟩

namespace Eight

/-- The points 1, 2 and 3 are represented by some false, some true and none. -/
abbrev Cube := Option Bool → Prop

/-- Closure adjoins just point 3. -/
def adjoin (x : Cube) : Cube
  | some i => x (some i)
  | none => True

/-- The ambient closure space for the eight-element example. -/
def space : ClosureSpace Cube where
  c := adjoin
  laws := by
    constructor
    · intro x i
      cases i
      · exact fun _ ↦ trivial
      · exact id
    · intro x y h i
      cases i
      · exact id
      · exact h _
    · intro x
      funext i
      cases i <;> rfl

/-- Embed the diamond with point 3 present precisely at its top. -/
def embed (a : Bool → Prop) : Cube
  | some i => a i
  | none => a false ∧ a true

/-- This representation uses the ambient inclusion order. -/
theorem inherited : Inherits embed := by
  intro a b
  refine ⟨fun h i ↦ h (some i), ?_⟩
  intro h i
  cases i with
  | none => exact fun p ↦ ⟨h false p.1, h true p.2⟩
  | some k => exact h k

/-- Outside the third coordinate all internal and ambient suprema agree. -/
theorem first_two (S : (Bool → Prop) → Prop) (i : Bool) :
    embed (Sup S) (some i) ↔ Sup (image embed S) (some i) := by
  change Sup S i ↔ _
  rw [sup_predicate, sup_predicate]
  constructor
  · exact fun ⟨a, ha, hi⟩ ↦ ⟨embed a, ⟨a, ha, rfl⟩, hi⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, hi⟩
    exact ⟨a, ha, hi⟩

/-- Adjoining point 3 therefore identifies the joins of every family. -/
theorem compatible : Compatible space.theta embed := by
  intro S
  rw [space.theta_c, space.theta_c]
  funext i
  cases i with
  | none => rfl
  | some k => exact propext (first_two S k)

/-- The zero map into the two-element total context. -/
def zero (_ : Cube) : Coproduct.Bit.{0} := fun _ ↦ False

/-- The characteristic function of the complement of the four agreement points. -/
def outside (x : Cube) : Coproduct.Bit.{0} := fun _ ↦ ¬∃ a, embed a = x

/-- Exactly the four embedded elements yield the same answer. -/
theorem agreement (x : Cube) : zero x = outside x ↔ ∃ a, embed a = x := by
  constructor
  · intro h
    by_contra hn
    exact (congrFun h PUnit.unit).mpr hn
  · intro h
    funext i
    exact propext ⟨False.elim, fun hn ↦ hn h⟩

/-- Explicitly the empty set, the first two singletons and the whole set. -/
theorem agreement_points (x : Cube) :
    zero x = outside x ↔ x = (fun _ ↦ False) ∨ x = (fun i ↦ i = some false) ∨
      x = (fun i ↦ i = some true) ∨ x = (fun _ ↦ True) := by
  rw [agreement]
  have lo : embed (fun _ ↦ False) = (fun _ ↦ False) := by
    funext k
    cases k <;> simp [embed]
  have hi : embed (fun _ ↦ True) = (fun _ ↦ True) := by
    funext k
    cases k <;> simp [embed]
  have one (i : Bool) : embed (Finite.axis i True) = (fun k ↦ k = some i) := by
    funext k
    cases i <;> cases k <;> simp [embed, Finite.axis, eq_comm]
  constructor
  · rintro ⟨a, rfl⟩
    rcases Finite.four a with rfl | rfl | rfl | rfl
    · exact Or.inl lo
    · exact Or.inr (Or.inl (one false))
    · exact Or.inr (Or.inr (Or.inl (one true)))
    · exact Or.inr (Or.inr (Or.inr hi))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨_, lo⟩
    · exact ⟨_, one false⟩
    · exact ⟨_, one true⟩
    · exact ⟨_, hi⟩

/-- Both functions are scale measures and their equalizer uses the inherited order. -/
theorem exact_equalizer :
    Scale space.theta Coproduct.total zero ∧ Scale space.theta Coproduct.total outside ∧
      IsEq space.theta zero outside (restriction inherited compatible) embed :=
  ⟨Coproduct.to_total _ _, Coproduct.to_total _ _, equalizer inherited compatible agreement⟩

/-- A predicate selecting the two singleton subsets of the first two points. -/
def singletons (a : Bool → Prop) : Prop := ∃ i, a = fun j ↦ j = i

/-- The join in the diamond is the whole set, the one in the cube omits point 3. -/
theorem binary_joins :
    embed (Sup singletons) = (fun _ ↦ True) ∧
    Sup (image embed singletons) = (fun i ↦ i ≠ none) := by
  have h (i : Bool) : Sup singletons i :=
    (sup_predicate _ _).mpr ⟨fun j ↦ j = i, ⟨i, rfl⟩, rfl⟩
  constructor
  · funext i
    apply propext
    cases i with
    | none => exact iff_true_intro ⟨h false, h true⟩
    | some k => exact iff_true_intro (h k)
  · funext i
    apply propext
    cases i with
    | some k => exact ⟨fun _ ↦ nofun, fun _ ↦ (first_two singletons k).mp (h k)⟩
    | none =>
      refine ⟨?_, fun hn ↦ (hn rfl).elim⟩
      intro e
      obtain ⟨_, ⟨_, ⟨k, rfl⟩, rfl⟩, hk⟩ := (sup_predicate _ _).mp e
      have v : false = k ∧ true = k := hk
      exact (Bool.false_ne_true (v.1.trans v.2.symm)).elim

/-- Even a nonempty ambient join can leave the agreement set. -/
theorem not_ambient : ¬ Ambient zero outside := by
  intro h
  have hS : ∀ x, image embed singletons x → zero x = outside x :=
    fun x ⟨a, _, e⟩ ↦ (agreement x).mpr ⟨a, e⟩
  obtain ⟨a, ha⟩ := (agreement _).mp (h _ hS)
  rw [binary_joins.2] at ha
  have v (i : Bool) : a i := (congrFun ha (some i)).mpr (by simp)
  exact (congrFun ha none).mp ⟨v false, v true⟩ rfl

end Eight
end ScaleChecks.Inherited
