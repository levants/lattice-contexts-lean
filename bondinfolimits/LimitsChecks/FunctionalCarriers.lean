module

public import LimitsChecks.ConceptsAndZero

/-! # Carriers of the equalizer of join-preserving infomorphisms -/

@[expose] public section
universe u v w
namespace LimitsChecks
open CharacterizationsChecks Lean.Order Lean.Order.PartialOrder Lean.Order.CompleteLattice

variable {X : Type u} {Y : Type v} {Z : Type w}
variable [Lean.Order.CompleteLattice X] [Lean.Order.CompleteLattice Y]
variable [Lean.Order.CompleteLattice Z]

/-- The object equalizer has ambient joins, including the empty one. -/
def objectCarrier {f h : X → Y} (hf : PreservesJoins f) (hh : PreservesJoins h) :
    JoinClosed (id : X → X) where
  closure := ⟨fun _ ↦ rel_refl, fun _ _ e ↦ e, fun _ ↦ rfl⟩
  mem a := f a = h a
  fixed _ _ := rfl
  joins S he := by
    change f (Sup S) = h (Sup S)
    rw [hf, hh]
    apply sup_congr
    intro y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (he x hx).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, he x hx⟩

theorem objectInclusion_joins {f h : X → Y} (hf : PreservesJoins f) (hh : PreservesJoins h) :
    PreservesJoins (fun x : (objectCarrier hf hh).Carrier ↦ x.val) :=
  (objectCarrier hf hh).sup_val

theorem objectFactor_joins {f h : X → Y} (hf : PreservesJoins f) (hh : PreservesJoins h)
    {a : Z → X} (ha : PreservesJoins a) (heq : ∀ z, f (a z) = h (a z)) :
    PreservesJoins (fun z ↦ (⟨a z, heq z⟩ : (objectCarrier hf hh).Carrier)) := by
  intro S
  apply Subtype.ext
  rw [(objectCarrier hf hh).sup_val]
  change a (Sup S) = _
  rw [ha]
  apply sup_congr
  intro x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, rfl⟩

theorem residualEqual_iff {g p : X → Y} (hg : PreservesJoins g) (hp : PreservesJoins p)
    (w : Y) : residual g w = residual p w ↔ ∀ v, g v ⊑ w ↔ p v ⊑ w := by
  constructor
  · intro he v
    rw [preservesJoins_adjunction hg, he, ← preservesJoins_adjunction hp]
  · intro he
    exact sup_congr he

/-- The meet of all equalizing upper bounds, taken in the ambient attribute lattice. -/
noncomputable def attributeHull (g p : X → Y) (y : Y) : Y :=
  iInf (fun w : {w : Y // residual g w = residual p w ∧ y ⊑ w} ↦ w.val)

theorem attributeHull_extensive (g p : X → Y) (y : Y) : y ⊑ attributeHull g p y :=
  le_iInf _ (fun w ↦ w.property.2)

theorem attributeHull_le {g p : X → Y} {y w : Y} (hw : residual g w = residual p w)
    (hy : y ⊑ w) : attributeHull g p y ⊑ w :=
  iInf_le (fun t : {t : Y // residual g t = residual p t ∧ y ⊑ t} ↦ t.val) ⟨w, hw, hy⟩

/-- The equalizing residuals are closed under every ambient meet. -/
theorem attributeMeet_mem {g p : X → Y} (hg : PreservesJoins g) (hp : PreservesJoins p)
    {T : Type w} (a : T → Y) (ha : ∀ t, residual g (a t) = residual p (a t)) :
    residual g (iInf a) = residual p (iInf a) := by
  apply (residualEqual_iff hg hp _).mpr
  intro v
  constructor
  · intro hv
    exact le_iInf _ (fun t ↦ ((residualEqual_iff hg hp _).mp (ha t) v).mp
      (rel_trans hv (iInf_le a t)))
  · intro hv
    exact le_iInf _ (fun t ↦ ((residualEqual_iff hg hp _).mp (ha t) v).mpr
      (rel_trans hv (iInf_le a t)))

theorem attributeHull_mem {g p : X → Y} (hg : PreservesJoins g) (hp : PreservesJoins p)
    (y : Y) : residual g (attributeHull g p y) = residual p (attributeHull g p y) :=
  attributeMeet_mem hg hp _ (fun w ↦ w.property.1)

noncomputable def attributeSystem {g p : X → Y} (hg : PreservesJoins g) (hp : PreservesJoins p) :
    JoinClosed (attributeHull g p) where
  closure := {
    extensive := attributeHull_extensive g p
    mono := fun _ y h ↦ attributeHull_le (attributeHull_mem hg hp y)
      (rel_trans h (attributeHull_extensive g p y))
    idem := fun y ↦ rel_antisymm (attributeHull_le (attributeHull_mem hg hp y) rel_refl)
      (attributeHull_extensive g p _) }
  mem w := residual g w = residual p w
  fixed w hw := rel_antisymm (attributeHull_le hw rel_refl) (attributeHull_extensive g p w)
  joins S _ := attributeHull_mem hg hp (Sup S)

abbrev attributeCarrier {g p : X → Y} (hg : PreservesJoins g) (hp : PreservesJoins p) :=
  (attributeSystem hg hp).Carrier

noncomputable def attributeQuotient {g p : X → Y} (hg : PreservesJoins g) (hp : PreservesJoins p)
    (y : Y) : attributeCarrier hg hp := ⟨attributeHull g p y, attributeHull_mem hg hp y⟩

theorem attributeAdj {g p : X → Y} (hg : PreservesJoins g) (hp : PreservesJoins p) :
    Adjunction (attributeQuotient hg hp) Subtype.val := by
  intro y w
  exact ⟨fun h ↦ rel_trans (attributeHull_extensive g p y) h, attributeHull_le w.property⟩

theorem attributeQuotient_val {g p : X → Y} (hg : PreservesJoins g) (hp : PreservesJoins p)
    (w : attributeCarrier hg hp) : attributeQuotient hg hp w.val = w :=
  Subtype.ext ((attributeSystem hg hp).fixed _ w.property)

theorem attributeEqualizes {g p : X → Y} (hg : PreservesJoins g) (hp : PreservesJoins p)
    (v : X) : attributeQuotient hg hp (g v) = attributeQuotient hg hp (p v) := by
  have eqv (w : attributeCarrier hg hp) := (residualEqual_iff hg hp _).mp w.property v
  apply rel_antisymm
  · exact (attributeAdj hg hp _ _).mpr ((eqv _).mpr (attributeHull_extensive g p _))
  · exact (attributeAdj hg hp _ _).mpr ((eqv _).mp (attributeHull_extensive g p _))

theorem residualFactor_mem {g p : X → Y} (hg : PreservesJoins g) (hp : PreservesJoins p)
    {b : Y → Z} (hb : PreservesJoins b) (heq : ∀ v, b (g v) = b (p v)) (z : Z) :
    residual g (residual b z) = residual p (residual b z) := by
  apply (residualEqual_iff hg hp _).mpr
  intro v
  rw [← preservesJoins_adjunction hb, ← preservesJoins_adjunction hb, heq]

theorem attributeFactor_joins {g p : X → Y} (hg : PreservesJoins g) (hp : PreservesJoins p)
    {b : Y → Z} (hb : PreservesJoins b) (heq : ∀ v, b (g v) = b (p v)) :
    PreservesJoins (fun w : attributeCarrier hg hp ↦ b w.val) :=
  adjunction_preservesJoins (h := fun z ↦ ⟨residual b z, residualFactor_mem hg hp hb heq z⟩)
    (fun w z ↦ preservesJoins_adjunction hb w.val z)

theorem attributeFactor_comp {g p : X → Y} (hg : PreservesJoins g) (hp : PreservesJoins p)
    {b : Y → Z} (hb : PreservesJoins b) (heq : ∀ v, b (g v) = b (p v)) (y : Y) :
    b (attributeQuotient hg hp y).val = b y := by
  apply rel_antisymm
  · apply (preservesJoins_adjunction hb _ _).mpr
    exact attributeHull_le (residualFactor_mem hg hp hb heq _) (le_residual rel_refl)
  · exact preservesJoins_mono hb _ _ (attributeHull_extensive g p y)

omit [Lean.Order.CompleteLattice Z] in
theorem attributeFactor_unique {g p : X → Y} (hg : PreservesJoins g) (hp : PreservesJoins p)
    {b : Y → Z} (k : attributeCarrier hg hp → Z) (hk : ∀ y, k (attributeQuotient hg hp y) = b y) :
    k = fun w ↦ b w.val := by
  funext w
  exact (congrArg k (attributeQuotient_val hg hp w)).symm.trans (hk w.val)

end LimitsChecks
