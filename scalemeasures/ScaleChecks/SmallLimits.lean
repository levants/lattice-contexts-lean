module

public import ScaleChecks.Reductions

/-!
# Small limits of scale measures in the presentation by surjections

Section 9. A diagram is indexed by its objects and its arrows. The cone equations
are imposed for every arrow, so the proof also works without imposing relations
between paths. Compatible tuples have the inherited order and coordinatewise joins.
We test closure of the image directly in the ambient product, including the empty join.
-/

@[expose] public section
noncomputable section
namespace ScaleChecks.SmallLimits
open CharacterizationsChecks LimitsChecks Lean.Order Lean.Order.PartialOrder
open BondChecks.Revision ScaleChecks.Coproduct
open scoped Std.Internal.Order

universe u
variable {I : Type u} {X L : I → Type u} [∀ i, Lean.Order.CompleteLattice (L i)]
variable {A : I → I → Type u}

/-- An arbitrary small diagram of surjections to complete lattices. -/
structure Diagram (X L : I → Type u) [∀ i, Lean.Order.CompleteLattice (L i)]
    (A : I → I → Type u) where
  p : ∀ i, X i → L i
  onto : ∀ i, Function.Surjective (p i)
  map : ∀ {i j}, A i j → X i → X j
  closed : ∀ {i j}, A i j → L i → L j
  joins : ∀ {i j} (a : A i j), PreservesJoins (closed a)
  square : ∀ {i j} (a : A i j) (x : X i), p j (map a x) = closed a (p i x)

variable (D : Diagram X L A)
variable {Y N Z M : Type u} [Lean.Order.CompleteLattice N] [Lean.Order.CompleteLattice M]

/-- Set limit of the object functions. -/
abbrev Tuples := {x : ∀ i, X i // ∀ {i j} (a : A i j), D.map a (x i) = x j}

/-- Exact comparison map, expressed in the whole product. -/
def compareTuple (s : Tuples D) : ∀ i, L i := fun i ↦ D.p i (s.val i)

/-- Equations defining the limit on extents. -/
def Compatible (b : ∀ i, L i) : Prop := ∀ {i j} (a : A i j), D.closed a (b i) = b j

/-- The comparison takes values in the compatible extent tuples. -/
theorem compatible_compare (s : Tuples D) : Compatible D (compareTuple D s) :=
  fun {_ j} a ↦ (D.square a _).symm.trans (congrArg (D.p j) (s.property a))

/-- Product evaluation preserves the empty join and all nonempty joins. -/
theorem eval_joins (i : I) : PreservesJoins (fun b : ∀ j, L j ↦ b i) :=
  fun S ↦ sup_apply S i

/-- Compatible tuples of extents form a complete lattice with the product joins. -/
def extentBase : JoinClosed (id : (∀ i, L i) → ∀ i, L i) where
  closure := ⟨fun _ ↦ rel_refl, fun _ _ h ↦ h, fun _ ↦ rfl⟩
  mem := Compatible D
  fixed := fun _ _ ↦ rfl
  joins := by
    intro S hs i j a
    change D.closed a ((Sup S) i) = (Sup S) j
    refine (preservesJoins_comp (eval_joins i) (D.joins a) S).trans ?_
    rw [sup_apply S j]
    apply sup_congr
    intro b
    exact ⟨fun ⟨x, hx, e⟩ ↦ ⟨x, hx, (hs x hx a).symm.trans e⟩,
      fun ⟨x, hx, e⟩ ↦ ⟨x, hx, (hs x hx a).trans e⟩⟩

/-- Restricting a join map into a join-closed subset preserves its join law. -/
theorem corestrict_joins {K : Type u} [Lean.Order.CompleteLattice K]
    (H : JoinClosed (id : K → K)) (g : N → H.Carrier)
    (hg : PreservesJoins (fun n ↦ (g n).val)) : PreservesJoins g := by
  intro S
  apply Subtype.ext
  rw [H.sup_val]
  change (g (Sup S)).val = Sup _
  refine (hg S).trans ?_
  apply sup_congr
  intro x
  exact ⟨fun ⟨n, hn, e⟩ ↦ ⟨g n, ⟨n, hn, rfl⟩, e⟩,
    fun ⟨_, ⟨n, hn, rfl⟩, e⟩ ↦ ⟨n, hn, e⟩⟩

/-- Universal property of compatible tuples in the category of complete join lattices. -/
theorem extent_limit :
    (∀ i, PreservesJoins (fun b : (extentBase D).Carrier ↦ b.val i)) ∧
    (∀ b : (extentBase D).Carrier, Compatible D b.val) ∧
    ∀ {K : Type u} [Lean.Order.CompleteLattice K] (h : ∀ i, K → L i),
      (∀ i, PreservesJoins (h i)) → (∀ k, Compatible D (fun i ↦ h i k)) →
      ∃! g : K → (extentBase D).Carrier, PreservesJoins g ∧ ∀ k i, (g k).val i = h i k := by
  refine ⟨fun i ↦ preservesJoins_comp (f := fun b : (extentBase D).Carrier ↦ b.val)
    ((extentBase D).sup_val) (eval_joins i), fun b ↦ b.property, ?_⟩
  intro K _ h hj hc
  let g : K → (extentBase D).Carrier := fun k ↦ ⟨_, hc k⟩
  exact ⟨g, ⟨corestrict_joins _ g (coordinateMap_joins h hj), fun _ _ ↦ rfl⟩,
    fun _ hg ↦ funext fun k ↦ Subtype.ext (funext (hg.2 k))⟩

/-- Image of the closure comparison map. -/
def Hit (b : ∀ i, L i) : Prop := ∃ s, compareTuple D s = b

/-- The image must be closed under all joins in the extent limit. -/
def Condition : Prop :=
  ∀ S : (∀ i, L i) → Prop, (∀ b, S b → Hit D b) → Hit D (Sup S)

/-- The comparison with codomain the extent limit, as written in the manuscript. -/
def comparison (s : Tuples D) : (extentBase D).Carrier :=
  ⟨compareTuple D s, compatible_compare D s⟩

/-- Computing closure under joins in the compatible subtype gives exactly the same test. -/
theorem extent_condition : Condition D ↔
    ∀ S : (extentBase D).Carrier → Prop,
      (∀ b, S b → ∃ s, comparison D s = b) → ∃ s, comparison D s = Sup S := by
  constructor
  · intro h S hs
    obtain ⟨s, he⟩ := h (image Subtype.val S) (by
      rintro _ ⟨b, hb, rfl⟩
      obtain ⟨t, rfl⟩ := hs b hb
      exact ⟨t, rfl⟩)
    exact ⟨s, Subtype.ext (he.trans (((extentBase D).sup_val S).symm))⟩
  · intro h S hs
    let T := fun b : (extentBase D).Carrier ↦ S b.val
    obtain ⟨s, he⟩ := h T (fun b hb ↦ by
      obtain ⟨t, ht⟩ := hs b.val hb
      exact ⟨t, Subtype.ext ht⟩)
    refine ⟨s, (congrArg Subtype.val he).trans (((extentBase D).sup_val T).trans ?_)⟩
    change Sup _ = Sup S
    apply sup_congr
    intro b
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hb
      obtain ⟨t, ht⟩ := hs _ hb
      exact ⟨comparison D t, show S (compareTuple D t) from ht.symm ▸ hb, ht⟩

/-- Exact arrows between two presentations, before quotienting by closed values. -/
def Arrow (q : Y → N) (r : Z → M) (f : Y → Z) : Prop :=
  ∃ h : N → M, PreservesJoins h ∧ ∀ y, r (f y) = h (q y)

/-- A cone satisfies the diagram equations as literal equalities of object values. -/
def Cone (q : Y → N) (f : ∀ i, Y → X i) : Prop :=
  (∀ i, Arrow q (D.p i) (f i)) ∧ ∀ {i j} (a : A i j) (y : Y), D.map a (f i y) = f j y

/-- Limit universal property over all surjective presentations, with exact uniqueness. -/
def IsLimit (q : Y → N) (f : ∀ i, Y → X i) : Prop :=
  Function.Surjective q ∧ Cone D q f ∧
  ∀ {W K : Type u} [Lean.Order.CompleteLattice K] (r : W → K), Function.Surjective r →
    ∀ g : ∀ i, W → X i, Cone D r g →
    ∃! k : W → Y, Arrow r q k ∧ ∀ i w, f i (k w) = g i w

/-- Existence quantifies over all candidate vertices and exact cones. -/
def HasLimit : Prop :=
  ∃ (W K : Type u) (_ : Lean.Order.CompleteLattice K) (r : W → K)
    (g : ∀ i, W → X i), IsLimit D r g

/-- From a two-element chain a map taking zero to bottom always preserves joins. -/
theorem bit_joins (b : N) :
    ∃ h : Bit.{u} → N, PreservesJoins h ∧
      ∀ z, (z PUnit.unit → h z = b) ∧ (¬z PUnit.unit → h z = bottom) := by
  classical
  let h : Bit.{u} → N := fun z ↦ if z PUnit.unit then b else bottom
  refine ⟨h, adjunction_preservesJoins (h := fun x _ ↦ b ⊑ x) ?_,
    fun z ↦ ⟨fun hz ↦ ite_eq_left hz, fun hz ↦ ite_eq_right hz⟩⟩
  intro z x
  change h z ⊑ x ↔ ∀ i, z i → b ⊑ x
  unfold h
  split
  · rename_i hz
    exact ⟨fun hb _ _ ↦ hb, fun h' ↦ h' _ hz⟩
  · rename_i hz
    exact ⟨fun _ i hi ↦ (hz (Subsingleton.elim i PUnit.unit ▸ hi)).elim, fun _ ↦ bottom_le _⟩

variable {q : Y → N} {f : ∀ i, Y → X i}

/-- Projecting a point over bottom gives a compatible tuple over all coordinate bottoms. -/
theorem bottom_tuple (h : IsLimit D q f) :
    ∃ t : Tuples D, ∀ i, D.p i (t.val i) = bottom := by
  obtain ⟨y, hy⟩ := h.1 bottom
  refine ⟨⟨fun i ↦ f i y, fun a ↦ h.2.1.2 a y⟩, fun i ↦ ?_⟩
  obtain ⟨k, hk, he⟩ := h.2.1.1 i
  exact (he y).trans ((congrArg k hy).trans (preserves_bottom hk))

/-- Every compatible object tuple is attained, by a cone on the two-element probe. -/
theorem limit_onto (h : IsLimit D q f) (s : Tuples D) :
    ∃ y, ∀ i, f i y = s.val i := by
  classical
  obtain ⟨t, ht⟩ := bottom_tuple D h
  let probes : Bit.{u} → Tuples D := fun z ↦ if z PUnit.unit then s else t
  let g := fun i (z : Bit.{u}) ↦ (probes z).val i
  have hg : Cone D id g := by
    refine ⟨fun i ↦ ?_, fun a z ↦ (probes z).property a⟩
    obtain ⟨k, hk, he⟩ := bit_joins (D.p i (s.val i))
    refine ⟨k, hk, fun z ↦ ?_⟩
    change D.p i ((probes z).val i) = k z
    unfold probes
    split
    · rename_i hz
      exact ((he z).1 hz).symm
    · rename_i hz
      exact (ht i).trans ((he z).2 hz).symm
  obtain ⟨k, hk, _⟩ := h.2.2 id Function.surjective_id g hg
  refine ⟨k (fun _ ↦ True), fun i ↦ ?_⟩
  exact (hk.2 i _).trans (by simp [g, probes])

/-- The unique set mediator of a cone, retaining the values in each fiber. -/
def tupleMap (hf : Cone D q f) (y : Y) : Tuples D :=
  ⟨fun i ↦ f i y, fun a ↦ hf.2 a y⟩

/-- The normalized components assemble to a single join map into the product. -/
theorem cone_normalized (hf : Cone D q f) :
    ∃ k : N → ∀ i, L i, PreservesJoins k ∧
      ∀ y, compareTuple D (tupleMap D hf y) = k (q y) := by
  choose h hh he using hf.1
  exact ⟨_, coordinateMap_joins h hh, fun y ↦ funext fun i ↦ he i y⟩

/-- The image of the normalized cone of a limit is precisely the image of the comparison. -/
theorem limit_image (h : IsLimit D q f) :
    ∃ k : N → ∀ i, L i, PreservesJoins k ∧ ∀ b, Hit D b ↔ ∃ n, k n = b := by
  obtain ⟨k, hk, he⟩ := cone_normalized D h.2.1
  refine ⟨k, hk, fun b ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨s, rfl⟩
    obtain ⟨y, hy⟩ := limit_onto D h s
    have e : tupleMap D h.2.1 y = s := Subtype.ext (funext hy)
    exact ⟨q y, (he y).symm.trans (congrArg (compareTuple D) e)⟩
  · rintro ⟨n, rfl⟩
    obtain ⟨y, rfl⟩ := h.1 n
    exact ⟨_, he y⟩

/-- All joins of attained tuples are attained, by taking a join at a limit vertex. -/
theorem necessary (hd : HasLimit D) : Condition D := by
  obtain ⟨Y, N, _, q, f, h⟩ := hd
  obtain ⟨k, hk, he⟩ := limit_image D h
  intro S hs
  apply (he _).mpr
  refine ⟨Sup (fun n ↦ S (k n)), (hk _).trans (sup_congr ?_)⟩
  intro b
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact hn
  · intro hb
    obtain ⟨n, hn⟩ := (he b).mp (hs b hb)
    exact ⟨n, show S (k n) from hn.symm ▸ hb, hn⟩

/-- Under the criterion, the attained extent tuples inherit the joins of the product. -/
def imageBase (hc : Condition D) : JoinClosed (id : (∀ i, L i) → ∀ i, L i) :=
  ⟨⟨fun _ ↦ rel_refl, fun _ _ h ↦ h, fun _ ↦ rfl⟩, Hit D, fun _ _ ↦ rfl, hc⟩

/-- Presentation on the object limit, with codomain reduced to the attained tuples. -/
def vertex (hc : Condition D) (s : Tuples D) : (imageBase D hc).Carrier :=
  ⟨compareTuple D s, s, rfl⟩

/-- This is a surjection onto its full extent carrier. -/
theorem vertex_onto (hc : Condition D) : Function.Surjective (vertex D hc) := by
  rintro ⟨_, s, rfl⟩
  exact ⟨s, rfl⟩

/-- Every projection is an exact arrow out of the constructed vertex. -/
theorem projections (hc : Condition D) :
    Cone D (vertex D hc) (fun i s ↦ s.val i) := by
  refine ⟨fun i ↦ ?_, fun a s ↦ s.property a⟩
  exact ⟨_, preservesJoins_comp (f := fun b : (imageBase D hc).Carrier ↦ b.val)
    ((imageBase D hc).sup_val) (eval_joins i), fun _ ↦ rfl⟩

/-- The normalized cone factors through the image, using surjectivity at its vertex. -/
theorem tuple_arrow (hc : Condition D) (hq : Function.Surjective q) (hf : Cone D q f) :
    Arrow q (vertex D hc) (tupleMap D hf) := by
  obtain ⟨k, hk, he⟩ := cone_normalized D hf
  have hit : ∀ n, Hit D (k n) := by
    intro n
    obtain ⟨y, rfl⟩ := hq n
    exact ⟨_, he y⟩
  let g : N → (imageBase D hc).Carrier := fun n ↦ ⟨k n, hit n⟩
  exact ⟨g, corestrict_joins _ g hk, fun y ↦ Subtype.ext (he y)⟩

/-- The ordinary tuple function gives the exact and unique limit mediator. -/
theorem realized (hc : Condition D) :
    IsLimit D (vertex D hc) (fun i s ↦ s.val i) := by
  refine ⟨vertex_onto D hc, projections D hc, ?_⟩
  intro W K _ r hr g hg
  exact ⟨tupleMap D hg, ⟨tuple_arrow D hc hr hg, fun _ _ ↦ rfl⟩,
    fun _ hf ↦ funext fun w ↦ Subtype.ext (funext fun i ↦ hf.2 i w)⟩

/-- Small limit criterion of Section 9, without a nonemptiness assumption on the diagram. -/
theorem limit_iff : HasLimit D ↔ Condition D :=
  ⟨necessary D, fun hc ↦ ⟨Tuples D, (imageBase D hc).Carrier, inferInstance,
    _, _, realized D hc⟩⟩

end ScaleChecks.SmallLimits
end
