module
public import LimitsChecks.EqualizerCriterion
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

/-! # Realization of Chu spaces and preservation of existing equalizers (Section 12)
ClassicalInfoContext uses predicates for the two truth values. No orders are imposed
on the objects or attributes of the testing cones in the ambient category.
-/
@[expose] public section
noncomputable section
universe u
namespace LimitsChecks.Chu
open CharacterizationsChecks BondChecks BondChecks.Categorical CategoryTheory CategoryTheory.Limits
open Lean.Order Lean.Order.PartialOrder
open UnrestrictedEqualizers

variable {X U : Type u}

/-- Both section families contain all intersections, including the empty ones. -/
def ClosedSections (I : X → U → Prop) : Prop :=
  QuotientColumns.Intersections (fun x ↦ {t | I x t}) ∧
  QuotientColumns.Intersections (fun t ↦ {x | I x t})

/-- The two orders are built independently, on the original carriers. -/
def realization (I : X → U → Prop) (c : ClosedSections I) :
    @Context X U (QuotientColumns.completeLattice _ c.1)
      (QuotientColumns.completeLattice _ c.2) := by
  let _ := QuotientColumns.completeLattice _ c.1
  let _ := QuotientColumns.completeLattice _ c.2
  exact {
    incidence := I
    lower_left := fun h hi ↦ h.1 hi
    lower_right := fun h hi ↦ h.1 hi
    join_left := by
      intro S t all
      exact (Set.ext_iff.mp (QuotientColumns.sup_column _ c.1 S) t).mpr all
    join_right := by
      intro x S all
      exact (Set.ext_iff.mp (QuotientColumns.sup_column _ c.2 S) x).mpr all }

/-- Intersections of rows of a lattice context are realized by joins of objects. -/
theorem rowIntersections [Lean.Order.CompleteLattice X] [Lean.Order.CompleteLattice U]
    (I : Context X U) : QuotientColumns.Intersections (fun x ↦ {t | I.incidence x t}) := by
  intro S
  refine ⟨Sup S, Set.ext fun t ↦ ?_⟩
  exact ⟨fun e x hx ↦ I.lower_left (le_sup S hx) e, I.join_left S t⟩

/-- The actual image of the fully faithful forgetful functor, with no quotient by equal rows. -/
theorem image_iff (A : ClassicalInfoContext.{u}) :
    (∃ K, underlyingInfo.obj K = A) ↔ ClosedSections A.original.incidence := by
  constructor
  · rintro ⟨K, rfl⟩
    exact ⟨rowIntersections K.original.context, rowIntersections K.original.context.transpose⟩
  · intro c
    let _ := QuotientColumns.completeLattice _ c.1
    let _ := QuotientColumns.completeLattice _ c.2
    exact ⟨⟨ofContext (realization _ c)⟩, rfl⟩

/-- The full subcategory is specified by incidence alone. -/
def sections : ObjectProperty ClassicalInfoContext.{u} :=
  fun A ↦ ClosedSections A.original.incidence

/-- Forgetting both orders lands in the full subcategory of realizable spaces. -/
def forgetOrders : FunctionalContext.{u} ⥤ sections.FullSubcategory :=
  sections.lift underlyingInfo (fun K ↦ (image_iff _).mp ⟨K, rfl⟩)

/-- All Chu maps lift because the unrestricted law makes no reference to order. -/
def fullyFaithful : forgetOrders.{u}.FullyFaithful where
  preimage a := underlyingInfoFullyFaithful.preimage a.hom
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- The correspondence is an equivalence with the indicated full subcategory. -/
def equivalence : FunctionalContext.{u} ≌ sections.FullSubcategory := by
  let _ := fullyFaithful.{u}.full
  let _ := fullyFaithful.{u}.faithful
  let _ : forgetOrders.{u}.EssSurj := by
    constructor
    rintro ⟨A, hA⟩
    obtain ⟨K, rfl⟩ := (image_iff A).mpr hA
    exact ⟨K, ⟨Iso.refl _⟩⟩
  let _ : forgetOrders.{u}.IsEquivalence :=
    ⟨inferInstance, inferInstance, inferInstance⟩
  exact forgetOrders.{u}.asEquivalence

variable {K L : FunctionalContext.{u}} (f h : K ⟶ L)

/-- The ambient Chu equalizer, even if the object agreement set is empty. -/
def space : ClassicalInfoContext.{u} :=
  ⟨⟨Objects f h, Attributes f h, fun a x ↦ a ∈ column f h x⟩⟩

/-- The ambient projection consists of the inclusion and the set coequalizer. -/
def arrow : space f h ⟶ underlyingInfo.obj K :=
  ⟨Subtype.val, q f h, quotient_incidence f h⟩

/-- The ambient fork uses the same two functions as the ordered construction. -/
def chuFork : Fork (underlyingInfo.map f) (underlyingInfo.map h) :=
  Fork.ofι (arrow f h)
    (PointInfo.ext (funext fun a ↦ a.property) (funext (Function.Coequalizer.condition _ _)))

/-- The factorization needs no order or join conditions on the test space. -/
def chuLift (s : Fork (underlyingInfo.map f) (underlyingInfo.map h)) : s.pt ⟶ space f h where
  obj z := ⟨s.ι.obj z, congrArg (fun k : s.pt ⟶ underlyingInfo.obj L ↦ k.obj z) s.condition⟩
  attr := Function.Coequalizer.desc _ _ s.ι.attr
    (funext fun v ↦ congrArg (fun k : s.pt ⟶ underlyingInfo.obj L ↦ k.attr v) s.condition)
  law := by
    intro z x
    obtain ⟨t, rfl⟩ := Function.Coequalizer.mk_surjective f.attr h.attr x
    exact s.ι.law z t

/-- The fork is limiting among all Chu spaces, including ones with empty carriers. -/
def chuLimit : IsLimit (chuFork f h) := by
  refine Fork.IsLimit.mk _ (chuLift f h) (fun _ ↦ PointInfo.ext rfl rfl) ?_
  intro s n hn
  apply PointInfo.ext
  · exact funext fun z ↦ Subtype.ext
      (congrArg (fun k : s.pt ⟶ underlyingInfo.obj K ↦ k.obj z) hn)
  · funext x
    obtain ⟨t, rfl⟩ := Function.Coequalizer.mk_surjective f.attr h.attr x
    exact congrArg (fun k : s.pt ⟶ underlyingInfo.obj K ↦ k.attr t) hn

/-- Pullback along the surjective quotient reflects and preserves row intersections. -/
theorem rows_iff : ClosedSections (space f h).original.incidence ↔
    QuotientColumns.Intersections (row f h) := by
  constructor
  · intro c S
    obtain ⟨b, hb⟩ := c.1 S
    exact ⟨b, Set.ext fun t ↦ Set.ext_iff.mp hb (q f h t)⟩
  · intro c
    refine ⟨?_, intersections f h⟩
    intro S
    obtain ⟨b, hb⟩ := c S
    refine ⟨b, Set.ext fun x ↦ ?_⟩
    obtain ⟨t, rfl⟩ := Function.Coequalizer.mk_surjective f.attr h.attr x
    exact Set.ext_iff.mp hb t

/-- Existence internally is equivalent to realizability of this precise ambient limit. -/
theorem exists_iff : HasEqualizer f h ↔ ∃ E, underlyingInfo.obj E = space f h := by
  rw [image_iff, rows_iff, ← meet_iff_intersections, hasEqualizer_iff_meets]

/-- Forgetting the orders preserves any equalizer that exists. -/
theorem preserves (he : HasEqualizer f h) :
    PreservesLimit (parallelPair f h) underlyingInfo := by
  have c := (meet_iff_intersections f h).mp ((hasEqualizer_iff_meets f h).mp he)
  let ord := QuotientColumns.completeLattice _ c
  let e := Equiv.refl (Objects f h)
  have law : RowLaw (K := K) (fun a ↦ (e a).val) := by
    intro S t
    exact Set.ext_iff.mp (QuotientColumns.sup_column _ c S) t
  apply preservesLimit_of_preserves_limit_cone (realizedIsLimit f h e law)
  refine (isLimitMapConeForkEquiv underlyingInfo (realizedFork f h e law).condition).symm ?_
  exact chuLimit f h

end LimitsChecks.Chu
end
