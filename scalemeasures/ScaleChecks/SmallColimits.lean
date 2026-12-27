module

public import ScaleChecks.Reductions

/-! # Small colimits of exact maps (Section 9)
We use surjections to complete lattices. The two component universal properties
are tested separately, with all equalities on functions, including in empty diagrams.
-/

@[expose] public section
noncomputable section
namespace ScaleChecks.SmallColimits
open CharacterizationsChecks LimitsChecks Lean.Order Lean.Order.PartialOrder
open Lean.Order.CompleteLattice
open scoped Std.Internal.Order

universe u
variable {X U Y V : Type u}
variable [Lean.Order.CompleteLattice X] [Lean.Order.CompleteLattice U]
variable [Lean.Order.CompleteLattice Y] [Lean.Order.CompleteLattice V]

/-- The surjection model on a hom-set, including uniqueness of the lower map. -/
theorem square (I : Context X U) (J : Context Y V) (f : X → Y) :
    Scale I J f ↔ ∃! h : Closed I.c → Closed J.c,
      PreservesJoins h ∧ ∀ x, closeObject J (f x) = h (closeObject I x) :=
  factorization I J f

/-- Realization identifies the projection with closure followed by an order isomorphism. -/
theorem projection {A : Type u} (p : A → X) (hp : Function.Surjective p) :
    let := fiberOrder p hp
    let I := realize p hp
    ∃ e : Closed I.c ≃ X, PreservesJoins e ∧ PreservesJoins e.symm ∧
      ∀ a, e (closeObject I a) = p a := by
  let := fiberOrder p hp
  let I := realize p hp
  let e : Closed I.c ≃ X :=
    { toFun := fun a ↦ p a.val
      invFun := fun b ↦ ⟨residual p b, (realized_extents p hp).1 b⟩
      left_inv := fun a ↦ Subtype.ext ((realized_extents p hp).2.1 _ a.property)
      right_inv := project_top p hp }
  refine ⟨e, adjunction_preservesJoins (h := e.symm) ?_,
    adjunction_preservesJoins (h := e) ?_, ?_⟩
  · exact fun a b ↦ preservesJoins_adjunction (project_joins p hp) a.val b
  · intro x a
    change residual p x ⊑ a.val ↔ x ⊑ p a.val
    have e := (realized_extents p hp).2.2 x (p a.val)
    rwa [(realized_extents p hp).2.1 _ a.property] at e
  · intro a
    change p ((realize p hp).c a) = _
    rw [realized_c, project_top p hp]

/-- On a realized surjection the ordinary closed subsets are exactly the inverse
images of principal ideals. This gives the closed sets in the Section 9 comparison. -/
theorem projectionIdeals {A : Type u} (p : A → X) (hp : Function.Surjective p) (S : A → Prop) :
    let := fiberOrder p hp
    (∃ t, (realize p hp).c t = t ∧ ∀ a, S a ↔ a ⊑ t) ↔ ∃ y, ∀ a, S a ↔ p a ⊑ y := by
  let := fiberOrder p hp
  have adj := preservesJoins_adjunction (project_joins p hp)
  constructor
  · rintro ⟨t, ht, hs⟩
    refine ⟨p t, fun a ↦ ?_⟩
    rw [adj, (realized_extents p hp).2.1 t ht]
    exact hs a
  · rintro ⟨y, hy⟩
    exact ⟨residual p y, (realized_extents p hp).1 y, fun a ↦ (hy a).trans (adj a y)⟩

/-- The hom-set adjunction in Section 9. An arrow to the identity projection is completely
specified by its join map, even before requiring the source projection to be onto. -/
def identityHom {A : Type u} (p : A → X) (M : Type u) [Lean.Order.CompleteLattice M] :
    { m : (A → M) × (X → M) // PreservesJoins m.2 ∧ ∀ a, m.1 a = m.2 (p a) } ≃
      { g : X → M // PreservesJoins g } where
  toFun m := ⟨m.val.2, m.property.1⟩
  invFun g := ⟨(g.val ∘ p, g.val), g.property, fun _ ↦ rfl⟩
  left_inv m := Subtype.ext (Prod.ext (funext fun a ↦ (m.property.2 a).symm) rfl)
  right_inv _ := rfl

/-- Naturality of the inverse correspondence under precomposition by a square and
postcomposition by a join map. The lower components agree by associativity. -/
theorem identityHom_natural {A B : Type u} (p : A → X) (q : B → Y)
    (f : A → B) (h : X → Y) (g : Y → U) (k : U → V)
    (sq : ∀ a, q (f a) = h (p a)) (hh : PreservesJoins h) (hg : PreservesJoins g)
    (hk : PreservesJoins k) :
    ∃ hj : PreservesJoins (k ∘ g ∘ h),
      ((identityHom p V).symm ⟨k ∘ g ∘ h, hj⟩).val =
        (k ∘ ((identityHom q U).symm ⟨g, hg⟩).val.1 ∘ f, k ∘ g ∘ h) := by
  have adj := adjunction_preservesJoins
    (f := k ∘ g ∘ h) (h := residual h ∘ residual g ∘ residual k)
    (fun a b ↦ (preservesJoins_adjunction hk _ _).trans
      ((preservesJoins_adjunction hg _ _).trans (preservesJoins_adjunction hh _ _)))
  refine ⟨adj, Prod.ext (funext fun a ↦ ?_) rfl⟩
  exact congrArg (k ∘ g) (sq a).symm

/-- In the space of principal ideals the closure of a subset is the ideal of its join.
This identifies the identity projection with the two-element-base right adjoint. -/
theorem principalHull (S : X → Prop) (x : X) :
    (∀ y, (∀ z, S z → z ⊑ y) → x ⊑ y) ↔ x ⊑ Sup S :=
  ⟨fun e ↦ e _ fun _ hz ↦ le_sup S hz, fun e _ ht ↦ rel_trans e (sup_le S ht)⟩

/-- A diagram may be given by generating arrows. Extra path equations are unnecessary. -/
structure Diagram where
  ι : Type u
  obj : ι → Type u
  ext : ι → Type u
  [ord : ∀ i, Lean.Order.CompleteLattice (ext i)]
  p : ∀ i, obj i → ext i
  onto : ∀ i, Function.Surjective (p i)
  edge : ι → ι → Type u
  f : ∀ {i j}, edge i j → obj i → obj j
  h : ∀ {i j}, edge i j → ext i → ext j
  joins : ∀ {i j} (e : edge i j), PreservesJoins (h e)
  law : ∀ {i j} (e : edge i j) x, p j (f e x) = h e (p i x)

attribute [instance] Diagram.ord
variable (D : Diagram.{u}) {S K A N : Type u}
variable [Lean.Order.CompleteLattice K] [Lean.Order.CompleteLattice N]

/-- A compatible family on sets. -/
def CoSet (s : ∀ i, D.obj i → S) : Prop :=
  ∀ ⦃i j⦄ (e : D.edge i j) x, s j (D.f e x) = s i x

/-- A compatible family in Sup. -/
def CoSup (k : ∀ i, D.ext i → K) : Prop :=
  (∀ i, PreservesJoins (k i)) ∧ ∀ ⦃i j⦄ (e : D.edge i j) a, k j (D.h e a) = k i a

/-- Object and extent legs of an exact cocone. -/
def Square (b : S → K) (s : ∀ i, D.obj i → S) (k : ∀ i, D.ext i → K) : Prop :=
  ∀ i x, b (s i x) = k i (D.p i x)

/-- Universal property of the set colimit. -/
def SetColim (s : ∀ i, D.obj i → S) : Prop :=
  CoSet D s ∧ ∀ (A : Type u) (a : ∀ i, D.obj i → A), CoSet D a →
    ∃! f : S → A, ∀ i x, f (s i x) = a i x

/-- Universal property of the extent colimit. -/
def SupColim (k : ∀ i, D.ext i → K) : Prop :=
  CoSup D k ∧ ∀ (N : Type u) [Lean.Order.CompleteLattice N] (n : ∀ i, D.ext i → N),
    CoSup D n → ∃! h : K → N, PreservesJoins h ∧ ∀ i x, h (k i x) = n i x

/-- The exact universal property. The lower mediator is forced by the upper one. -/
def Colim (b : S → K) (s : ∀ i, D.obj i → S) (k : ∀ i, D.ext i → K) : Prop :=
  Function.Surjective b ∧ CoSet D s ∧ CoSup D k ∧ Square D b s k ∧
  ∀ (A N : Type u) [Lean.Order.CompleteLattice N] (q : A → N), Function.Surjective q →
    ∀ (a : ∀ i, D.obj i → A) (n : ∀ i, D.ext i → N),
    CoSet D a → CoSup D n → Square D q a n →
    ∃! f : S → A, (∀ i x, f (s i x) = a i x) ∧
      ∃ h : K → N, PreservesJoins h ∧ ∀ y, q (f y) = h (b y)

/-- Existence allows every surjection and every choice of legs. -/
def ExistsColim : Prop :=
  ∃ (S K : Type u) (_ : Lean.Order.CompleteLattice K) (b : S → K)
    (s : ∀ i, D.obj i → S) (k : ∀ i, D.ext i → K), Colim D b s k

variable {D} {b : S → K} {s : ∀ i, D.obj i → S} {k : ∀ i, D.ext i → K}

/-- Tests into nonempty sets over the singleton lattice. -/
theorem setTest (c : Colim D b s k) (a : ∀ i, D.obj i → A) (ha : CoSet D a)
    (ne : Nonempty A) : ∃! f : S → A, ∀ i x, f (s i x) = a i x := by
  let T := PEmpty.{u+1} → Prop
  have eq (x y : T) : x = y := funext fun i ↦ nomatch i
  let t : T := fun _ ↦ False
  obtain ⟨f, hf, hu⟩ := c.2.2.2.2 A T (fun _ ↦ t)
    (fun y ↦ ⟨ne.some, eq _ _⟩) a (fun _ _ ↦ t) ha
    ⟨fun _ _ ↦ eq _ _, fun _ _ _ _ ↦ rfl⟩ (fun _ _ ↦ rfl)
  exact ⟨f, hf.1, fun g hg ↦ hu g ⟨hg, fun _ ↦ t, fun _ ↦ eq _ _, fun _ ↦ rfl⟩⟩

/-- Every object comes from a leg, tested by two-valued functions. -/
theorem covered (c : Colim D b s k) (y : S) : ∃ i x, s i x = y := by
  let F : S → Coproduct.Bit.{u} := fun z _ ↦ ∃ i x, s i x = z
  let G : S → Coproduct.Bit.{u} := fun _ _ ↦ True
  have h := setTest c (fun _ _ ↦ G y) (fun _ _ _ _ ↦ rfl) ⟨G y⟩
  have eq := h.unique (y₁ := F) (y₂ := G)
    (fun i x ↦ funext fun _ ↦ propext ⟨fun _ ↦ trivial, fun _ ↦ ⟨i, x, rfl⟩⟩)
    (fun _ _ ↦ rfl)
  exact (congrFun (congrFun eq y) PUnit.unit).mpr trivial

/-- This also handles tests with empty codomain. -/
theorem setPart (c : Colim D b s k) : SetColim D s := by
  refine ⟨c.2.1, fun A a ha ↦ ?_⟩
  obtain ⟨z, _⟩ := c.1 bottom
  obtain ⟨i, x, _⟩ := covered c z
  exact setTest c a ha ⟨a i x⟩

/-- Testing an exact colimit against identity projections proves preservation by normalization. -/
theorem supPart (c : Colim D b s k) : SupColim D k := by
  refine ⟨c.2.2.1, fun N _ n hn ↦ ?_⟩
  let a := fun i x ↦ n i (D.p i x)
  have ha : CoSet D a := by
    intro i j e x
    unfold a
    rw [D.law, hn.2 e]
  obtain ⟨f, ⟨hf, h, hj, hh⟩, hu⟩ := c.2.2.2.2 N N id Function.surjective_id
    a n ha hn (fun _ _ ↦ rfl)
  change ∀ z, f z = h (b z) at hh
  refine ⟨h, ⟨hj, ?_⟩, ?_⟩
  · intro i l
    obtain ⟨x, rfl⟩ := D.onto i l
    rw [← c.2.2.2.1 i x, ← hh, hf]
  · rintro g ⟨gj, gh⟩
    have eq : (fun z ↦ g (b z)) = f := hu _
      ⟨fun i x ↦ (congrArg g (c.2.2.2.1 i x)).trans (gh i _), g, gj, fun _ ↦ rfl⟩
    funext z
    obtain ⟨y, rfl⟩ := c.1 z
    exact (congrFun eq y).trans (hh y)

/-- Component colimits with a surjective comparison give the exact colimit. -/
theorem assemble (hs : SetColim D s) (hk : SupColim D k) (sq : Square D b s k)
    (hb : Function.Surjective b) : Colim D b s k := by
  refine ⟨hb, hs.1, hk.1, sq, fun A N _ q _ a n ha hn hq ↦ ?_⟩
  obtain ⟨f, hf, hu⟩ := hs.2 A a ha
  obtain ⟨h, hj, he⟩ := (hk.2 N n hn).exists
  refine ⟨f, ⟨hf, h, hj, ?_⟩, fun g hg ↦ hu g hg.1⟩
  have co : CoSet D (fun i x ↦ q (a i x)) :=
    fun _ _ e x ↦ congrArg q (ha e x)
  have eq : (fun y ↦ q (f y)) = fun y ↦ h (b y) :=
    (hs.2 N _ co).unique (fun i x ↦ congrArg q (hf i x))
      (fun i x ↦ (congrArg h (sq i x)).trans ((he i _).trans (hq i x).symm))
  exact congrFun eq

/-- In any Sup colimit, every value has to be individually represented if the
exact colimit exists. Joint generation under joins alone would not suffice. -/
theorem represented (hk : SupColim D k) (hc : ExistsColim D) (z : K) :
    ∃ i x, k i (D.p i x) = z := by
  obtain ⟨T, L, inst, q, t, l, c⟩ := hc
  have hl := supPart c
  obtain ⟨v, hv, ve⟩ := (hl.2 K k hk.1).exists
  obtain ⟨w, hw, we⟩ := (hk.2 L l hl.1).exists
  have eq : v ∘ w = id := (hk.2 K k hk.1).unique
    ⟨BondChecks.Revision.preservesJoins_comp (f := w) (g := v) hw hv,
      fun i x ↦ (congrArg v (we i x)).trans (ve i x)⟩
    ⟨adjunction_preservesJoins (h := id) (fun _ _ ↦ Iff.rfl), fun _ _ ↦ rfl⟩
  obtain ⟨y, hy⟩ := c.1 (w z)
  obtain ⟨i, x, rfl⟩ := covered c y
  exact ⟨i, x, by rw [← ve, ← c.2.2.2.1, hy]; exact congrFun eq z⟩

/-- The comparison is the unique map induced by the component colimits. -/
theorem comparison (hs : SetColim D s) (hk : SupColim D k) :
    ∃! b : S → K, Square D b s k := by
  apply hs.2 K (fun i x ↦ k i (D.p i x))
  intro i j e x
  dsimp only
  rw [D.law, hk.1.2 e]

/-- Small colimit criterion, including empty diagrams. -/
theorem colimit_iff (hs : SetColim D s) (hk : SupColim D k) (sq : Square D b s k) :
    ExistsColim D ↔ Function.Surjective b := by
  constructor
  · intro hc z
    obtain ⟨i, x, rfl⟩ := represented hk hc z
    exact ⟨s i x, sq i x⟩
  · exact fun hb ↦ ⟨S, K, inferInstance, b, s, k, assemble hs hk sq hb⟩

end ScaleChecks.SmallColimits
