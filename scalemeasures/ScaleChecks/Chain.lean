module

public import ScaleChecks.SmallColimits

/-! # A chain of finite powersets without an exact colimit (Section 9) -/
@[expose] public section
noncomputable section
namespace ScaleChecks.Chain
open CharacterizationsChecks SmallColimits Lean.Order Lean.Order.PartialOrder
open scoped Std.Internal.Order
variable {A : Type*} {B : Type*} {N : Type*} [Lean.Order.CompleteLattice N]

/-- A singleton predicate. -/
def atom (a : A) : A → Prop := fun x ↦ x = a

/-- Direct images take atoms to atoms. -/
theorem map_atom (f : A → B) (x : A) : image f (atom x) = atom (f x) := by
  funext y
  exact propext ⟨fun ⟨_, e, h⟩ ↦ e ▸ h.symm, fun h ↦ ⟨x, rfl, h.symm⟩⟩

/-- A join map out of a powerset is determined by its singleton values. -/
theorem determined {f g : (A → Prop) → N} (hf : PreservesJoins f)
    (hg : PreservesJoins g) (h : ∀ x, f (atom x) = g (atom x)) : f = g := by
  have eq (b : N) : residual f b = residual g b := by
    funext x
    have test (r : A → Prop) : atom x ⊑ r ↔ r x :=
      ⟨fun hr ↦ hr x rfl, fun hx y hy ↦ (show y = x from hy).symm ▸ hx⟩
    apply propext
    rw [← test (residual f b), ← test (residual g b),
      ← preservesJoins_adjunction hf, ← preservesJoins_adjunction hg, h]
  funext s
  apply rel_antisymm
  · rw [preservesJoins_adjunction hf, eq, ← preservesJoins_adjunction hg]
  · rw [preservesJoins_adjunction hg, ← eq, ← preservesJoins_adjunction hf]

/-- Extend generators by taking joins over subsets. -/
def extend (r : A → N) (s : A → Prop) := Sup (image r s)

/-- Extension is left adjoint to the lower tests on generators. -/
theorem extend_joins (r : A → N) : PreservesJoins (extend r) := by
  apply adjunction_preservesJoins (h := fun b x ↦ r x ⊑ b)
  intro s b
  exact ⟨fun h x hx ↦ rel_trans (le_sup (image r s) ⟨x, hx, rfl⟩) h,
    fun h ↦ sup_le _ fun _ ⟨x, hx, e⟩ ↦ e ▸ h x hx⟩

/-- Extension recovers the chosen generator. -/
theorem extend_atom (r : A → N) (x : A) : extend r (atom x) = r x := by
  unfold extend
  rw [map_atom]
  exact rel_antisymm (sup_le _ fun _ h ↦ (show _ = r x from h) ▸ rel_refl)
    (le_sup _ (show atom (r x) (r x) from rfl))

/-- The stages use the first n natural numbers, starting at zero. -/
def stages : Diagram.{0} where
  ι := Nat
  obj i := Fin i → Prop
  ext i := Fin i → Prop
  p _ := id
  onto _ := Function.surjective_id
  edge i j := PLift (i ≤ j)
  f e := image (Fin.castLE e.down)
  h e := image (Fin.castLE e.down)
  joins _ := image_preservesJoins _
  law _ _ := rfl

/-- The structure maps into the countable powerset. -/
def inc (i : Nat) : (Fin i → Prop) → Nat → Prop := image Fin.val

/-- Every compatible family extends uniquely from singletons. -/
theorem powerset_colimit : SupColim stages inc := by
  constructor
  · refine ⟨fun _ ↦ image_preservesJoins _, ?_⟩
    intro i j e s
    exact (congrFun (image_comp (Fin.castLE e.down) Fin.val) s).symm
  intro N _ n hn
  change ∀ i : Nat, (Fin i → Prop) → N at n
  let r := fun i : Nat ↦ n (i+1) (atom ⟨i, Nat.lt_succ_self i⟩)
  have gen (i : Nat) (x : Fin i) : n i (atom x) = r x.val := by
    have h := hn.2 (i := x.val+1) (j := i) ⟨x.isLt⟩ (atom ⟨x.val, Nat.lt_succ_self _⟩)
    change n i (image (Fin.castLE x.isLt) (atom ⟨x.val, Nat.lt_succ_self _⟩)) = _ at h
    rw [map_atom] at h
    exact h
  refine ⟨extend r, ⟨extend_joins r, ?_⟩, ?_⟩
  · intro i
    apply congrFun
    apply determined (f := extend r ∘ inc i)
      (BondChecks.Revision.preservesJoins_comp (f := inc i) (g := extend r)
        (image_preservesJoins Fin.val) (extend_joins r)) (hn.1 i)
    intro x
    change extend r (image Fin.val (atom x)) = _
    rw [map_atom, extend_atom]
    exact (gen _ _).symm
  · rintro g ⟨hg, he⟩
    apply determined hg (extend_joins r)
    intro x
    rw [extend_atom]
    have h := he (x+1) (atom ⟨x, Nat.lt_succ_self x⟩)
    unfold inc at h
    rw [map_atom] at h
    exact h

/-- Subsets lying in some finite initial segment. -/
abbrev Bounded := {s : Nat → Prop // ∃ i, ∀ x, s x → x < i}

/-- A finite stage as a subset of the bounded subsets. -/
def leg (i : Nat) (s : Fin i → Prop) : Bounded :=
  ⟨inc i s, i, fun _ ⟨x, _, e⟩ ↦ e ▸ x.isLt⟩

/-- Extending a predicate along the inclusion does not lose information. -/
theorem inc_inj (i : Nat) : Function.Injective (inc i) := by
  have mem (s : Fin i → Prop) (x : Fin i) : inc i s x.val ↔ s x :=
    ⟨fun ⟨y, hy, e⟩ ↦ Fin.ext e ▸ hy, fun h ↦ ⟨x, h, rfl⟩⟩
  intro s t h
  funext x
  exact propext ((mem s x).symm.trans ((congrFun h x.val).to_iff.trans (mem t x)))

/-- Every bounded subset occurs in a stage. -/
theorem leg_onto (s : Bounded) : ∃ i x, leg i x = s := by
  obtain ⟨i, hi⟩ := s.property
  refine ⟨i, fun x ↦ s.val x.val, Subtype.ext (funext fun x ↦ propext ?_)⟩
  exact ⟨fun ⟨y, hy, e⟩ ↦ e ▸ hy, fun h ↦ ⟨⟨x, hi x h⟩, h, rfl⟩⟩

/-- Two representatives become equal in a common finite stage. -/
theorem agree {A : Type} {a : ∀ i, stages.obj i → A} (ha : CoSet stages a)
    (i j : Nat) (x : Fin i → Prop) (y : Fin j → Prop) (e : leg i x = leg j y) :
    a i x = a j y := by
  let m := max i j
  let u : stages.edge i m := ⟨le_max_left _ _⟩
  let v : stages.edge j m := ⟨le_max_right _ _⟩
  have z : stages.f u x = stages.f v y := inc_inj m <|
    (powerset_colimit.1.2 u x).trans ((congrArg Subtype.val e).trans
      (powerset_colimit.1.2 v y).symm)
  exact (ha u x).symm.trans ((congrArg (a m) z).trans (ha v y))

/-- The actual set colimit consists of bounded subsets. -/
theorem set_colimit : SetColim stages leg := by
  refine ⟨fun _ _ e x ↦ Subtype.ext (powerset_colimit.1.2 e x), ?_⟩
  intro A a ha
  let m := fun s ↦ a (leg_onto s).choose (leg_onto s).choose_spec.choose
  have h (i : Nat) (x : Fin i → Prop) : m (leg i x) = a i x :=
    agree ha _ i _ x (leg_onto (leg i x)).choose_spec.choose_spec
  refine ⟨m, h, fun g hg ↦ funext fun s ↦ ?_⟩
  obtain ⟨i, x, rfl⟩ := leg_onto s
  exact (hg i x).trans (h i x).symm

/-- The comparison for this chain is the inclusion of bounded subsets. -/
theorem comparison_inclusion : Square stages Subtype.val leg inc := fun _ _ ↦ rfl

/-- No finite stage represents the whole set of natural numbers. -/
theorem no_colimit : ¬ ExistsColim stages := by
  intro hc
  obtain ⟨i, s, e⟩ := represented powerset_colimit hc (fun _ ↦ True)
  obtain ⟨x, _, hx⟩ := (congrFun e i).mpr trivial
  exact Nat.ne_of_lt x.isLt hx

end ScaleChecks.Chain
