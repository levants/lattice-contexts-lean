module

public import ScaleChecks.Basic
public import LimitsChecks.Functional
public import BondChecksComparison
public import ScaleChecks.Realization

/-!
# Products and exact coproducts of scale measures

The universal properties quantify over arbitrary contexts and compare the actual
object functions. The coordinate formulas are valid for an empty index type.
-/

@[expose] public section
universe u v w x y z
namespace ScaleChecks
open CharacterizationsChecks BondChecks LimitsChecks Lean.Order Lean.Order.PartialOrder
open Lean.Order.CompleteLattice
open scoped Std.Internal.Order

section Products
variable {T : Type u} {X : T → Type v} {U : T → Type w}
variable [∀ t, Lean.Order.CompleteLattice (X t)] [∀ t, Lean.Order.CompleteLattice (U t)]
variable (I : ∀ t, Context (X t) (U t))
variable {A : Type x} {B : Type y} [Lean.Order.CompleteLattice A] [Lean.Order.CompleteLattice B]
variable {D : Context A B}

/-- The extents of a product are exactly tuples of extents, with pointwise order. -/
theorem product_extents (b : ∀ t, X t) :
    (coordinate I).c b = b ↔ ∀ t, (I t).c (b t) = b t := by
  rw [coordinate_c]
  exact ⟨fun h t ↦ congrFun h t, fun h ↦ funext h⟩

/-- Evaluation at a coordinate is a scale measure. -/
theorem scale_projection (t : T) : Scale (coordinate I) (I t) (fun a ↦ a t) :=
  (scale_iff_info _ _ _).mpr ⟨_, (functionalProjection I t).law⟩

variable {f : ∀ t, A → X t}

/-- The bound for the tuple map is the meet of the component bounds. -/
theorem pair_bound (hf : ∀ t, Scale D (I t) (f t)) {b : ∀ t, X t}
    (hb : (coordinate I).c b = b) (a : A) :
    (fun t ↦ f t a) ⊑ b ↔ a ⊑ LimitsChecks.iInf (fun t ↦ residual (f t) (b t)) := by
  have h t := (hf t _ ((product_extents I b).mp hb t)).2 a
  exact ⟨fun ha ↦ le_iInf _ (fun t ↦ (h t).mp (ha t)),
    fun ha t ↦ (h t).mpr (rel_trans ha (iInf_le _ t))⟩

/-- Pairing residual in Proposition on products, including the empty meet. -/
theorem pair_residual (hf : ∀ t, Scale D (I t) (f t)) {b : ∀ t, X t}
    (hb : (coordinate I).c b = b) :
    residual (fun a t ↦ f t a) b = LimitsChecks.iInf (fun t ↦ residual (f t) (b t)) :=
  residual_principal (pair_bound I hf hb)

/-- Pairing is a scale measure, including the unique map into the terminal product. -/
theorem scale_pair (hf : ∀ t, Scale D (I t) (f t)) :
    Scale D (coordinate I) (fun a t ↦ f t a) := by
  intro b hb
  rw [pair_residual I hf hb]
  exact ⟨closed_iInf D.c_closure _ (fun t ↦ (hf t _ ((product_extents I b).mp hb t)).1),
    pair_bound I hf hb⟩

/-- Universal property at the level of exact functions. -/
theorem scale_product (hf : ∀ t, Scale D (I t) (f t)) :
    ∃ g : A → ∀ t, X t, Scale D (coordinate I) g ∧ (∀ a t, g a t = f t a) ∧
      ∀ k : A → ∀ t, X t, (∀ a t, k a t = f t a) → k = g :=
  ⟨_, scale_pair I hf, fun _ _ ↦ rfl, fun _ hk ↦ funext (fun a ↦ funext (hk a))⟩

/-- For an empty family both carriers are singletons, incidence is total and the map is unique. -/
theorem empty_product [IsEmpty T] (D : Context A B) :
    Subsingleton (∀ t, X t) ∧ Subsingleton (∀ t, U t) ∧
    (∀ a b, (coordinate I).incidence a b) ∧
    ∃ g : A → ∀ t, X t, Scale D (coordinate I) g ∧ ∀ k, k = g := by
  let f : ∀ t, A → X t := fun t ↦ isEmptyElim t
  have xs : Subsingleton (∀ t, X t) := ⟨fun _ _ ↦ funext fun t ↦ isEmptyElim t⟩
  exact ⟨xs, ⟨fun _ _ ↦ funext fun t ↦ isEmptyElim t⟩, fun _ _ t ↦ isEmptyElim t,
    _, scale_pair I (D := D) (f := f) (fun t ↦ isEmptyElim t),
    fun _ ↦ funext fun _ ↦ xs.elim _ _⟩

omit [Lean.Order.CompleteLattice A] in
/-- Normalization of the tuple mediator can be computed in each coordinate separately. -/
theorem normalized_pair (f : ∀ t, A → X t) (a : A) (t : T) :
    ((coordinate I).c (fun s ↦ f s a)) t = (I t).c (f t a) := by
  rw [coordinate_c]

variable {Y : T → Type x} {V : T → Type y}
variable [∀ t, Lean.Order.CompleteLattice (Y t)] [∀ t, Lean.Order.CompleteLattice (V t)]
variable (J : ∀ t, Context (Y t) (V t)) {g : ∀ t, X t → Y t}

/-- Residual of a product of scale measures at a closed tuple. -/
theorem coordinate_residual (hg : ∀ t, Scale (I t) (J t) (g t)) {b : ∀ t, Y t}
    (hb : (coordinate J).c b = b) :
    residual (fun (a : ∀ t, X t) t ↦ g t (a t)) b = fun t ↦ residual (g t) (b t) := by
  apply residual_principal
  intro a
  have h t := (hg t _ ((product_extents J b).mp hb t)).2 (a t)
  exact ⟨fun ha t ↦ (h t).mp (ha t), fun ha t ↦ (h t).mpr (ha t)⟩

/-- The pointwise product of arrows is a scale measure. -/
theorem scale_coordinate (hg : ∀ t, Scale (I t) (J t) (g t)) :
    Scale (coordinate I) (coordinate J) (fun a t ↦ g t (a t)) :=
  scale_pair J (f := fun t (a : ∀ s, X s) ↦ g t (a t))
    (fun t ↦ (hg t).comp (scale_projection I t))

omit [∀ t, Lean.Order.CompleteLattice (X t)] [∀ t, Lean.Order.CompleteLattice (Y t)] in
/-- Coordinatewise composition is ordinary function composition. -/
theorem coordinate_comp {Z : T → Type z} (h : ∀ t, Y t → Z t) (g : ∀ t, X t → Y t) :
    (fun (b : ∀ t, Y t) t ↦ h t (b t)) ∘ (fun a t ↦ g t (a t)) =
      (fun (a : ∀ t, X t) t ↦ (h t ∘ g t) (a t)) := rfl

omit [∀ t, Lean.Order.CompleteLattice (X t)] in
/-- The pointwise identity is the identity on the product. -/
theorem coordinate_id : (fun (a : ∀ t, X t) t ↦ id (a t)) = id := rfl

/-- Any companion for evaluation induces precisely the projection bond. -/
theorem induced_projection (t : T) (a : Info (coordinate I) (I t))
    (ha : ∀ b, a.obj b = b t) : a.induced = projectionBond I t := by
  apply Bond.ext
  intro b v
  rw [Info.induced_incidence, ha]
  rfl

/-- Comparison takes the product cone to a universal cone for arbitrary bonds. -/
theorem bond_preserves_product (a : ∀ t, Info (coordinate I) (I t))
    (ha : ∀ t b, (a t).obj b = b t) (R : ∀ t, Bond D (I t)) :
    ∃ P : Bond D (coordinate I), (∀ t, Bond.comp (a t).induced P = R t) ∧
      ∀ Q, (∀ t, Bond.comp (a t).induced Q = R t) → Q = P := by
  have he t := induced_projection I t (a t) (ha t)
  simp only [he]
  exact bond_product D I R

end Products

namespace Coproduct
variable {T : Type u} {X U : T → Type u}
variable [∀ t, Lean.Order.CompleteLattice (X t)] [∀ t, Lean.Order.CompleteLattice (U t)]
variable (I : ∀ t, Context (X t) (U t))
variable {E V : Type u} [Lean.Order.CompleteLattice E] [Lean.Order.CompleteLattice V]

/-- Universal extension and exact uniqueness for an arbitrary family of legs. -/
def IsSum (D : Context E V) (ι : ∀ t, X t → E) : Prop :=
  (∀ t, Scale (I t) D (ι t)) ∧
    ∀ {Y W : Type u} [Lean.Order.CompleteLattice Y] [Lean.Order.CompleteLattice W] (J : Context Y W)
      (f : ∀ t, X t → Y), (∀ t, Scale (I t) J (f t)) →
      ∃ k : E → Y, Scale D J k ∧ (∀ t a, k (ι t a) = f t a) ∧
        ∀ g, Scale D J g → (∀ t a, g (ι t a) = f t a) → g = k

/-- Existence permits any object and attribute orders in the given universe. -/
def HasSum : Prop :=
  ∃ (E V : Type u) (_ : Lean.Order.CompleteLattice E) (_ : Lean.Order.CompleteLattice V)
    (D : Context E V)
    (ι : ∀ t, X t → E), IsSum I D ι

/-- The two-element chain as predicates on a singleton, in any universe. -/
abbrev Bit := PUnit.{u+1} → Prop

/-- Two objects and universal incidence for detecting object equality. -/
def total : Context Bit.{u} Bit.{u} := power (fun _ _ ↦ True)

/-- The separated two-element context, with the attribute chain reversed by complement. -/
def separated : Context Bit.{u} Bit.{u} := power (fun _ _ ↦ False)

/-- Complement on the attribute side identifies incidence with the order test. -/
theorem separated_incidence (a b : Bit.{u}) :
    separated.incidence a (fun p ↦ ¬b p) ↔ a ⊑ b := by
  constructor
  · exact fun h p hp ↦ Classical.byContradiction (h p hp p)
  · intro h p hp q hq
    cases p
    cases q
    exact hq (h _ hp)

/-- All predicates on the singleton are extents of the separated context. -/
theorem separated_c (b : Bit.{u}) : separated.c b = b := by
  unfold Context.c separated
  rw [power_F, power_G]
  funext x
  apply propext
  constructor
  · intro h
    by_contra hn
    exact h x (fun y hy ↦ hn (Subsingleton.elim y x ▸ hy))
  · exact fun hx y h ↦ h x hx

/-- Every function to the total test context admits a constant companion. -/
theorem to_total (D : Context E V) (k : E → Bit.{u}) : Scale D total k := by
  refine (scale_iff_info _ _ _).mpr ⟨fun _ ↦ bottom, fun x _ ↦ ⟨?_, ?_⟩⟩
  · exact fun _ _ _ _ _ ↦ trivial
  · exact fun _ ↦ D.join_right x _ (fun _ h ↦ h.elim)

/-- No context is initial, since it has two different constant maps to the total test. -/
theorem no_initial (D : Context E V) :
    ∃ f g : E → Bit.{u}, Scale D total f ∧ Scale D total g ∧ f ≠ g := by
  refine ⟨fun _ _ ↦ True, fun _ _ ↦ False, to_total D _, to_total D _, ?_⟩
  intro h
  exact (congrFun (congrFun h bottom) PUnit.unit).mp trivial

variable {D : Context E V} {ι : ∀ t, X t → E}

/-- Universal uniqueness forces joint surjectivity even without a generator object. -/
theorem jointly_surjective (h : IsSum I D ι) (x : E) : ∃ t a, ι t a = x := by
  by_contra hn
  let f : ∀ t, X t → Bit.{u} := fun _ _ _ ↦ False
  obtain ⟨k, _, _, uniq⟩ := h.2 total f (fun t ↦ to_total _ _)
  have e₁ := uniq (fun _ _ ↦ False) (to_total D _) (fun _ _ ↦ rfl)
  have e₂ := uniq (fun y _ ↦ y = x) (to_total D _)
    (fun t a ↦ funext (fun _ ↦ propext ⟨fun e ↦ hn ⟨t, a, e⟩, False.elim⟩))
  exact (congrFun (congrFun (e₂.trans e₁.symm) x) PUnit.unit).mp rfl

/-- All object values lie below the top extent. -/
theorem le_top (D : Context E V) (a : E) : a ⊑ D.G bottom :=
  (D.incidence_iff_le_G _ _).mp (D.join_right _ _ (fun _ h ↦ h.elim))

/-- The test for factor i sends just the nonbottom closure fibers of i to the top. -/
noncomputable def test (i t : T) (x : X t) : Bit.{u} :=
  fun _ ↦ t = i ∧ ¬x ⊑ (I t).c bottom

/-- The inverse bound is the top extent or the bottom extent. -/
theorem scale_test (i t : T) : Scale (I t) separated (test I i t) := by
  classical
  apply scale_of_principal
  intro b _
  by_cases h : t = i ∧ ¬ b PUnit.unit
  · refine ⟨(I t).c bottom, (I t).c_closure.idem _, fun x ↦ ⟨?_, ?_⟩⟩
    · intro hx
      by_contra hn
      exact h.2 (hx PUnit.unit ⟨h.1, hn⟩)
    · exact fun hx _ he ↦ (he.2 hx).elim
  · refine ⟨(I t).G bottom, (I t).GFG _, fun x ↦ ⟨fun _ ↦ le_top _ _, ?_⟩⟩
    intro _ p hp
    cases p
    by_contra hn
    exact h ⟨hp.1, hn⟩

/-- A nontrivial extent lattice has an object outside the bottom fiber. -/
theorem exists_detected (i : T) (h : ¬ Subsingleton (Closed (I i).c)) :
    ∃ a, test I i i a PUnit.unit := by
  by_contra hn
  have all (a : Closed (I i).c) : a.val = (I i).c bottom := by
    apply rel_antisymm
    · by_contra hm
      exact hn ⟨a.val, rfl, hm⟩
    · exact ((I i).c_closure.le_closed_iff a.property).mpr (bottom_le _)
  exact h ⟨fun a b ↦ Subtype.ext ((all a).trans (all b).symm)⟩

/-- Mediators into the separated test are monotone on all objects. -/
theorem test_mono {k : E → Bit.{u}} (hk : Scale D separated k) :
    monotone k := by
  obtain ⟨g, hg⟩ := (scale_iff_info _ _ _).mp hk
  intro a b hab
  have he := normalized_mono hg a b hab
  change separated.c (k a) ⊑ separated.c (k b) at he
  rw [separated_c, separated_c] at he
  exact he

/-- At most one nontrivial extent lattice can occur in a coproduct. -/
theorem necessity (h : HasSum I) (i j : T)
    (hi : ¬ Subsingleton (Closed (I i).c)) (hj : ¬ Subsingleton (Closed (I j).c)) :
    i = j := by
  obtain ⟨E, V, _, _, D, ι, h⟩ := h
  obtain ⟨a, ha, ea, _⟩ := h.2 separated (test I i) (scale_test I i)
  obtain ⟨b, hb, eb, _⟩ := h.2 separated (test I j) (scale_test I j)
  obtain ⟨xi, hxi⟩ := exists_detected I i hi
  obtain ⟨xj, hxj⟩ := exists_detected I j hj
  have ha' := test_mono ha _ _ (le_top D (ι i xi)) PUnit.unit
  have hb' := test_mono hb _ _ (le_top D (ι j xj)) PUnit.unit
  rw [ea] at ha'
  rw [eb] at hb'
  have hai := ha' hxi
  have hbj := hb' hxj
  obtain ⟨t, x, he⟩ := jointly_surjective I h (D.G bottom)
  rw [← he, ea] at hai
  rw [← he, eb] at hbj
  exact hai.1.symm.trans hbj.1

/-- Any scale measure out of a context with one extent is bounded by every target extent. -/
theorem trivial_bound {Y W : Type u} [Lean.Order.CompleteLattice Y] [Lean.Order.CompleteLattice W]
    {J : Context Y W} {f : E → Y} (h : Subsingleton (Closed D.c))
    (hf : Scale D J f) (b : Y) (hb : J.c b = b) (x : E) : f x ⊑ b := by
  obtain ⟨a, ha, he⟩ := hf.principal _ hb
  have hx := congrArg Subtype.val (h.elim (closeObject D x) ⟨a, ha⟩)
  apply (he x).mpr
  change D.c x = a at hx
  rw [← hx]
  exact D.le_c _

/-- Map the designated factor by closure and the other factors to the least extent. -/
noncomputable def collapse (i : T) (z : Sigma X) : Closed (I i).c := by
  classical
  exact if h : z.1 = i then closeObject (I i) (h ▸ z.2) else closeObject (I i) bottom

/-- On the chosen factor the quotient records precisely its original closure. -/
theorem collapse_self (i : T) (a : X i) :
    collapse I i ⟨i, a⟩ = closeObject (I i) a := by
  classical
  simp [collapse]

/-- The remaining factors lie in the bottom fiber. -/
theorem collapse_other {i t : T} (h : t ≠ i) (a : X t) :
    collapse I i ⟨t, a⟩ = closeObject (I i) bottom := by
  classical
  simp [collapse, h]

/-- Every extent is covered by its copy in the designated factor. -/
theorem collapse_onto (i : T) : Function.Surjective (collapse I i) := by
  intro b
  exact ⟨⟨i, b.val⟩, (collapse_self I i b.val).trans (Subtype.ext b.property)⟩

/-- The inverse cut of each injection has a closed generator. -/
theorem injection_bound (i t : T) (b : Closed (I i).c) :
    ∃ a, (I t).c a = a ∧ ∀ x, collapse I i ⟨t, x⟩ ⊑ b ↔ x ⊑ a := by
  by_cases h : t = i
  · subst t
    refine ⟨b.val, b.property, fun x ↦ ?_⟩
    rw [collapse_self]
    exact (I i).c_closure.le_closed_iff b.property
  · refine ⟨(I t).G bottom, (I t).GFG _, fun x ↦ ?_⟩
    rw [collapse_other I h]
    exact ⟨fun _ ↦ le_top _ _, fun _ ↦
      ((I i).c_closure.le_closed_iff b.property).mpr (bottom_le _)⟩

/-- The mediator uses the right adjoint from the one possibly nontrivial factor. -/
theorem mediator_bound (i : T) (others : ∀ t, t ≠ i → Subsingleton (Closed (I t).c))
    {Y W : Type u} [Lean.Order.CompleteLattice Y] [Lean.Order.CompleteLattice W]
    (J : Context Y W) (f : ∀ t, X t → Y) (hf : ∀ t, Scale (I t) J (f t))
    (b : Y) (hb : J.c b = b) :
    ∃ a : Closed (I i).c, ∀ z : Sigma X, f z.1 z.2 ⊑ b ↔ collapse I i z ⊑ a := by
  obtain ⟨a, ha, he⟩ := (hf i).principal b hb
  refine ⟨⟨a, ha⟩, ?_⟩
  rintro ⟨t, x⟩
  by_cases h : t = i
  · subst t
    rw [collapse_self]
    exact (he x).trans ((I i).c_closure.le_closed_iff ha).symm
  · rw [collapse_other I h]
    exact ⟨fun _ ↦ ((I i).c_closure.le_closed_iff ha).mpr (bottom_le _),
      fun _ ↦ trivial_bound (others t h) (hf t) b hb x⟩

/-- Nonemptiness allows a designated factor even if every extent lattice is trivial. -/
theorem select_factor [Nonempty T]
    (h : ∀ i j, (¬ Subsingleton (Closed (I i).c)) → (¬ Subsingleton (Closed (I j).c)) → i = j) :
    ∃ i, ∀ t, t ≠ i → Subsingleton (Closed (I t).c) := by
  by_cases he : ∃ i, ¬ Subsingleton (Closed (I i).c)
  · obtain ⟨i, hi⟩ := he
    exact ⟨i, fun t ht ↦ Classical.byContradiction fun hn ↦ ht (h t i hn hi)⟩
  · exact ⟨Classical.arbitrary T, fun t _ ↦ Classical.byContradiction fun hn ↦ he ⟨t, hn⟩⟩

/-- Two separated two-element contexts cannot have a coproduct. -/
theorem separated_pair : ¬ HasSum (fun _ : Bool ↦ separated.{0}) := by
  have h : ¬ Subsingleton (Closed separated.{0}.c) := by
    intro hs
    have he := congrArg Subtype.val
      (hs.elim ⟨fun _ ↦ True, separated_c _⟩ ⟨fun _ ↦ False, separated_c _⟩)
    exact (congrFun he PUnit.unit).mp trivial
  intro hs
  cases necessity _ hs true false h h

/-- A singleton total context as the power context on two empty sets. -/
def one : Context (Empty → Prop) (Empty → Prop) := power (fun _ _ ↦ True)

/-- The product of two singleton total contexts has singleton carriers and total incidence. -/
theorem one_product :
    Subsingleton (Bool → Empty → Prop) ∧
      ∀ a b, (coordinate (fun _ : Bool ↦ one)).incidence a b := by
  exact ⟨⟨fun _ _ ↦ funext fun _ ↦ funext fun x ↦ nomatch x⟩, fun _ _ _ x ↦ nomatch x⟩

/-- The two summands choose the two distinct predicates on the singleton. -/
def leg (i : Bool) (_ : Empty → Prop) : Bit.{0} := fun _ ↦ i = true

/-- Every object of the total test context is one of the two selected points. -/
theorem leg_onto (b : Bit.{0}) : ∃ i, leg i bottom = b := by
  by_cases h : b PUnit.unit
  · exact ⟨true, funext fun x ↦ by cases x; exact propext ⟨fun _ ↦ h, fun _ ↦ rfl⟩⟩
  · exact ⟨false, funext fun x ↦ by cases x; exact propext ⟨nofun, fun p ↦ (h p).elim⟩⟩

/-- Two singleton total contexts have the total two-object context as coproduct. -/
theorem one_coproduct : IsSum (fun _ : Bool ↦ one) total leg := by
  classical
  refine ⟨fun i ↦ to_total _ _, ?_⟩
  intro Y W _ _ J f hf
  let k : Bit.{0} → Y := fun b ↦ if b PUnit.unit then f true bottom else f false bottom
  have legs (i : Bool) (a : Empty → Prop) : k (leg i a) = f i a := by
    have ha : a = bottom := funext fun x ↦ nomatch x
    subst a
    cases i <;> simp [k, leg]
  refine ⟨k, scale_of_principal ?_, legs, ?_⟩
  · intro b hb
    refine ⟨total.G bottom, total.GFG _, fun x ↦ ⟨fun _ ↦ le_top _ _, fun _ ↦ ?_⟩⟩
    obtain ⟨i, rfl⟩ := leg_onto x
    rw [legs]
    exact trivial_bound ⟨fun _ _ ↦ Subtype.ext (funext fun z ↦ nomatch z)⟩ (hf i) b hb _
  · intro g _ hg
    funext x
    obtain ⟨i, rfl⟩ := leg_onto x
    exact (hg i _).trans (legs i _).symm

/-- The set injections into the prescribed realization satisfy the coproduct property. -/
theorem realized_sum (i : T) (others : ∀ t, t ≠ i → Subsingleton (Closed (I t).c)) :
    let := fiberOrder (collapse I i) (collapse_onto I i)
    IsSum I (realize (collapse I i) (collapse_onto I i)) (fun t a ↦ ⟨t, a⟩) := by
  let := fiberOrder (collapse I i) (collapse_onto I i)
  refine ⟨fun t ↦ (into_realize _ (collapse_onto I i) (I t) _).mpr (injection_bound I i t), ?_⟩
  intro Y W _ _ J f hf
  let k : Sigma X → Y := fun z ↦ f z.1 z.2
  refine ⟨k, (from_realize _ (collapse_onto I i) J k).mpr (mediator_bound I i others J f hf),
    fun _ _ ↦ rfl, ?_⟩
  intro g _ hg
  exact funext fun z ↦ hg z.1 z.2

/-- Exact coproduct existence criterion for a nonempty small family. -/
theorem criterion [Nonempty T] :
    HasSum I ↔ ∀ i j, (¬ Subsingleton (Closed (I i).c)) →
      (¬ Subsingleton (Closed (I j).c)) → i = j := by
  refine ⟨necessity I, fun h ↦ ?_⟩
  obtain ⟨i, hi⟩ := select_factor I h
  let := fiberOrder (collapse I i) (collapse_onto I i)
  exact ⟨Sigma X, Rev (Closed (I i).c), inferInstance, inferInstance, _, _, realized_sum I i hi⟩

end Coproduct
end ScaleChecks
