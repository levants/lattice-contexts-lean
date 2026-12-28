module

public import BondChecksFactorization
public import Mathlib.CategoryTheory.Subobject.Basic
public import Mathlib.Data.Fintype.BigOperators

/-!
# Subobjects as actual families of target objects

Take joins in the closed extents. Requiring the ambient meets as well
would exclude some subobjects. The inverse of the order isomorphism
retains the whole attribute lattice and restricts incidence literally.
-/

@[expose] public section

universe u

set_option backward.isDefEq.respectTransparency false

namespace BondChecks.JoinImages
open CharacterizationsChecks Lean.Order Lean.Order.PartialOrder
open CategoryTheory BondChecks.Categorical BondChecks.Subcontexts
open BondChecks.ImageChecks BondChecks.RestrictionChecks BondChecks.FactorizationChecks

variable {X U Y V : Type u}
variable [Lean.Order.CompleteLattice X] [Lean.Order.CompleteLattice U]
variable [Lean.Order.CompleteLattice Y] [Lean.Order.CompleteLattice V]
variable {I : Context X U} {J : Context Y V}

/-- The identity case of the restriction test, expressed by equality of row ranges. -/
theorem identity_test (H : Context X V) (e : X → Y)
    (h : ∀ x t, H.incidence x t ↔ J.incidence (e x) t) :
    (∃ q : Bond J H, Bond.comp (inclusionBond J H e h) q = Bond.id J) ↔
      Set.range H.F = Set.range J.F := by
  rw [factors_iff (Bond.id J) H e h, subset_iff_rows (Bond.id J) H e h]
  constructor
  · intro hr
    exact Set.Subset.antisymm (by rintro _ ⟨x, rfl⟩; exact ⟨e x, (sup_congr (h x)).symm⟩)
      (by rintro _ ⟨y, rfl⟩; exact hr y)
  · intro he y
    change J.F y ∈ Set.range H.F
    rw [he]
    exact ⟨y, rfl⟩

/-- Closure under arbitrary joins in Fix c, including the empty join. -/
def Admissible (J : Context Y V) (S : Set Y) : Prop :=
  (∀ b, b ∈ S → J.c b = b) ∧
  ∀ T : Y → Prop, (∀ b, T b → b ∈ S) → J.c (Sup T) ∈ S

theorem image_admissible (R : Bond I J) : Admissible J (imageSet R) := by
  constructor
  · rintro _ ⟨z, rfl⟩
    exact image_closed R z
  · intro T h
    let P : Image R → Prop := fun z ↦ T z.val
    have he : image (fun z : Image R ↦ z.val) P = T := by
      funext b
      apply propext
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hz
      · intro hb
        obtain ⟨z, rfl⟩ := h b hb
        exact ⟨z, hb, rfl⟩
    exact ⟨Sup P, (image_sup_val R P).trans (by rw [he])⟩

/-- A fresh type so that the order is inherited even when Y has other instances. -/
def Carrier (S : {s : Set Y // Admissible J s}) := {y : Y // y ∈ S.val}

variable (S : {s : Set Y // Admissible J s})

instance carrierOrder : Lean.Order.PartialOrder (Carrier S) where
  rel a b := a.val ⊑ b.val
  rel_refl := rel_refl
  rel_trans := rel_trans
  rel_antisymm h k := Subtype.ext (rel_antisymm h k)

/-- The ambient closure of a join is the least upper bound in the family. -/
noncomputable instance carrierLattice : Lean.Order.CompleteLattice (Carrier S) where
  toPartialOrder := inferInstance
  has_sup T := by
    let a := Sup (image (fun b : Carrier S ↦ b.val) T)
    refine ⟨⟨J.c a, S.property.2 _ (fun _ ⟨b, _, he⟩ ↦ he ▸ b.property)⟩, ?_⟩
    intro b
    constructor
    · intro h z hz
      change J.c a ⊑ b.val at h
      change z.val ⊑ b.val
      exact rel_trans (le_sup _ ⟨z, hz, rfl⟩) (rel_trans (J.c_closure.extensive a) h)
    · intro h
      change J.c a ⊑ b.val
      apply (J.c_closure.le_closed_iff (S.property.1 _ b.property)).mpr
      exact sup_le _ (fun _ ⟨z, hz, he⟩ ↦ he ▸ h z hz)

/-- A retained upper bound can be used directly in the incidence axiom. -/
noncomputable def restricted : Context (Carrier S) V := by
  apply restrictObject J (fun b ↦ b.val) (fun _ _ h ↦ h)
  intro T t ht
  let a := Sup (image (fun b : Carrier S ↦ b.val) T)
  let z : Carrier S := ⟨J.c a, S.property.2 _ (fun _ ⟨b, _, he⟩ ↦ he ▸ b.property)⟩
  have hz : Sup T ⊑ z :=
    sup_le T (fun b hb ↦ show b.val ⊑ J.c a from
      rel_trans (le_sup _ ⟨b, hb, rfl⟩) (J.c_closure.extensive a))
  apply J.lower_left (show (Sup T).val ⊑ J.c a from hz)
  rw [J.incidence_iff_le_F, show J.F (J.c a) = J.F a from J.FGF a]
  exact (J.incidence_iff_le_F _ _).mp (J.join_left _ t (fun _ ⟨b, hb, he⟩ ↦ he ▸ ht b hb))

/-- The rows used before Corollary 10.17, in the notation of Lemma 5.1.
For a retained object b, the two principal ideals form a classical
concept. Membership in its intent gives exactly the restricted incidence.
This checks the comparison with the first step of Kauer and Krupka's
construction, without assuming closure under ambient meets. -/
theorem selected_concept_row (b : Carrier S) :
    up J.incidence (fun y ↦ y ⊑ b.val) = (fun v ↦ v ⊑ J.F b.val) ∧
    down J.incidence (fun v ↦ v ⊑ J.F b.val) = (fun y ↦ y ⊑ b.val) ∧
    (∀ v, v ⊑ J.F b.val ↔ (restricted S).incidence b v) := by
  refine ⟨?_, ?_, fun v ↦ (J.incidence_iff_le_F b.val v).symm⟩
  · funext v
    apply propext
    rw [up_principal, sup_principal]
  · funext y
    apply propext
    rw [down_principal, sup_principal]
    change (y ⊑ J.c b.val) ↔ _
    rw [S.property.1 _ b.property]

/-- A monomorphism with the retained incidence and the original attributes. -/
noncomputable def embed : ofContext (restricted S) ⟶ ofContext J :=
  inclusionBond J (restricted S) Subtype.val (fun _ _ ↦ Iff.rfl)

instance embed_mono : Mono (embed S) :=
  inclusion_mono J (restricted S) Subtype.val (fun _ _ ↦ Iff.rfl)

theorem embed_image : imageSet (embed S) = S.val := by
  ext b
  rw [imageSet_iff]
  change (∃ z : Carrier S, J.c z.val = b) ↔ _
  constructor
  · rintro ⟨z, rfl⟩
    rw [S.property.1 _ z.property]
    exact z.property
  · intro hb
    exact ⟨⟨b, hb⟩, S.property.1 b hb⟩

variable {B : LatticeContext.{u}}

/-- Passing to Mathlib's chosen representative does not change the image. -/
theorem mk_image {A : LatticeContext.{u}} (m : A ⟶ B) [Mono m] :
    imageSet (Subobject.mk m).arrow = imageSet m :=
  Set.Subset.antisymm
    ((factors_through_mono_iff _ m).mp
      ⟨(Subobject.underlyingIso m).hom, Subobject.underlyingIso_hom_comp_eq_mk m⟩)
    ((factors_through_mono_iff m _).mp
      ⟨(Subobject.underlyingIso m).inv, Subobject.underlyingIso_arrow m⟩)

theorem order_test (P Q : Subobject B) :
    imageSet P.arrow ⊆ imageSet Q.arrow ↔ P ≤ Q := by
  rw [← factors_through_mono_iff P.arrow Q.arrow]
  exact ⟨fun ⟨f, hf⟩ ↦ Subobject.le_of_comm f hf,
    fun h ↦ ⟨Subobject.ofLE P Q h, Subobject.ofLE_arrow h⟩⟩

/-- Corollary 10.17, with the inverse given by actual object restriction. -/
noncomputable def classification (B : LatticeContext.{u}) :
    Subobject B ≃o {s : Set B.objects // Admissible B.context s} where
  toFun P := ⟨imageSet P.arrow, image_admissible P.arrow⟩
  invFun s := Subobject.mk (embed s)
  left_inv P := by
    let s := (⟨imageSet P.arrow, image_admissible P.arrow⟩ :
      {s : Set B.objects // Admissible B.context s})
    have he : imageSet (Subobject.mk (embed s)).arrow = imageSet P.arrow :=
      (mk_image (embed s)).trans (embed_image s)
    exact le_antisymm ((order_test _ _).mp he.subset) ((order_test _ _).mp he.symm.subset)
  right_inv s := Subtype.ext ((mk_image (embed s)).trans (embed_image s))
  map_rel_iff' := order_test _ _

end BondChecks.JoinImages

namespace BondChecks.TwoPoints
open CharacterizationsChecks Lean.Order BondChecks.JoinImages
open scoped Std.Internal.Order

/-! The points 1 and 2 in the paper are false and true, respectively. -/

/-- Restricting the object set of the inequality polarity leaves every subset closed. -/
theorem all_closed {A : Type} (e : A → Bool) (he : Function.Injective e) (p : A → Prop) :
    (power (fun a b ↦ e a ≠ b)).c p = p := by
  classical
  rw [raw_c]
  funext a
  apply propext
  constructor
  · intro h
    by_contra ha
    exact h (e a) (fun x hx hxa ↦ ha (he hxa ▸ hx)) rfl
  · exact fun ha _ hb ↦ hb a ha

/-- The three selected subsets of the two-point carrier. -/
noncomputable def chain : Finset (Bool → Prop) := by
  classical
  exact {fun _ ↦ False, fun x ↦ x = false, fun _ ↦ True}

theorem chain_card : Fintype.card ↥chain = 3 := by
  classical
  have h₀ : (fun _ : Bool ↦ False) ≠ (fun x ↦ x = false) :=
    fun h ↦ (congrFun h false).mpr rfl
  have h₁ : (fun _ : Bool ↦ False) ≠ (fun _ ↦ True) :=
    fun h ↦ (congrFun h true).mpr trivial
  have h₂ : (fun x : Bool ↦ x = false) ≠ (fun _ ↦ True) :=
    fun h ↦ Bool.noConfusion ((congrFun h true).mpr trivial)
  rw [Fintype.card_coe]
  unfold chain
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simpa only [Finset.mem_singleton] using h₂
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h₀, h₁⟩

/-- Membership has a simple implication form that survives arbitrary unions. -/
theorem chain_iff (p : Bool → Prop) : p ∈ chain ↔ (p true → p false) := by
  classical
  simp only [chain, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl) h
    · exact h
    · exact rfl
    · trivial
  · intro h
    by_cases ht : p true
    · right; right
      funext x
      cases x <;> simp [ht, h ht]
    by_cases hf : p false
    · right; left
      funext x
      cases x <;> simp [ht, hf]
    left
    funext x
    cases x <;> simp [ht, hf]

theorem chain_admissible : Admissible (power (fun x y : Bool ↦ x ≠ y)) (↑chain) := by
  have hc := all_closed id Function.injective_id
  refine ⟨fun p _ ↦ hc p, ?_⟩
  intro T h
  rw [show (power (fun x y : Bool ↦ x ≠ y)).c (Sup T) = Sup T from hc (Sup T)]
  apply (chain_iff _).mpr
  intro ht
  obtain ⟨p, hp, hpt⟩ := (sup_predicate T true).mp ht
  exact (sup_predicate T false).mpr ⟨p, hp, (chain_iff p).mp (h p hp) hpt⟩

/-- No point restriction can even have a bijection of extents with this family. -/
theorem no_point_restriction (A : Bool → Prop) :
    ¬ Nonempty (({x // A x} → Prop) ≃ ↥chain) := by
  classical
  rintro ⟨e⟩
  have hc := Fintype.card_congr e
  rw [Fintype.card_fun, Fintype.card_prop, chain_card] at hc
  have hb := Fintype.card_subtype_le A
  rw [Fintype.card_bool] at hb
  have cases' : Fintype.card {x // A x} = 0 ∨ Fintype.card {x // A x} = 1 ∨
      Fintype.card {x // A x} = 2 := by omega
  rcases cases' with h | h | h <;> rw [h] at hc <;> contradiction

/-- The explicit identification used to count the extents of a point restriction. -/
def pointExtents (A : Bool → Prop) :
    ({x // A x} → Prop) ≃ (power (fun x : {x // A x} ↦ fun y ↦ x.val ≠ y)).Extent where
  toFun p := ⟨p, all_closed Subtype.val Subtype.val_injective p⟩
  invFun a := a.val
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl

/-- The actual subobject of the lifted polarity and its range in the powerset. -/
noncomputable def chainSubobject :=
  (classification (Categorical.ofContext (power (fun x y : Bool ↦ x ≠ y)))).symm
    ⟨(↑chain : Set (Bool → Prop)), chain_admissible⟩

theorem chain_range :
    RestrictionChecks.imageSet chainSubobject.arrow = (↑chain : Set (Bool → Prop)) :=
  congrArg Subtype.val
    ((classification (Categorical.ofContext (power (fun x y : Bool ↦ x ≠ y)))).apply_symm_apply
      ⟨(↑chain : Set (Bool → Prop)), chain_admissible⟩)

end BondChecks.TwoPoints
