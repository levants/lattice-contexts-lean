module

public import BondChecksUniqueness
public import Mathlib.Data.Set.Lattice.Image

/-!
# Functional and relational descriptions on the original carriers

The first section recovers a point map from a powerset map by evaluating it
on singletons. The closed-fiber lemmas identify the two relational components
with principal ideals. The last sections compare the polarity and the target
image, and compute that image on the three-element chain.
-/

@[expose] public section

universe u v w z

namespace BondChecks.DirectImages
open CharacterizationsChecks
open scoped Std.Internal.Order

/-- These two conditions recognize direct images, including on empty carriers. -/
def PointGenerated {A : Type u} {B : Type v} (H : Set A → Set B) : Prop :=
  (∀ S : Set (Set A), H (⋃₀ S) = ⋃₀ (H '' S)) ∧
  ∀ a : A, ∃ b : B, H {a} = {b}

/-- Unions reconstruct the map once the images of its singletons are known. -/
theorem pointGenerated_iff {A : Type u} {B : Type v} (H : Set A → Set B) :
    PointGenerated H ↔ ∃ f : A → B, H = Set.image f := by
  classical
  constructor
  · rintro ⟨unions, points⟩
    choose f hf using points
    refine ⟨f, funext fun S ↦ ?_⟩
    let atoms : Set (Set A) := (fun a : A ↦ {a}) '' S
    have cover : ⋃₀ atoms = S := by ext a; simp [atoms]
    calc
      H S = H (⋃₀ atoms) := congrArg H cover.symm
      _ = ⋃₀ (H '' atoms) := unions atoms
      _ = f '' S := by ext b; simp [atoms, hf, eq_comm]
  · rintro ⟨f, rfl⟩
    constructor
    · intro S
      exact Set.image_sUnion
    · intro a
      exact ⟨f a, Set.image_singleton⟩

/-- Lift a predicate-level powerset map to Mathlib sets. -/
abbrev onSets {A : Type u} {B : Type v} (H : (A → Prop) → B → Prop) (S : Set A) : Set B :=
  Set.ofPred (H (· ∈ S))

/-- In §6 the direct image on sets and the predicate image describe the same map. -/
theorem onSets_eq_image_iff {A : Type u} {B : Type v} (H : (A → Prop) → B → Prop) (f : A → B) :
    onSets H = Set.image f ↔ H = image f := by
  constructor
  · intro h
    funext P b
    change (b ∈ onSets H (Set.ofPred P)) = _
    rw [h]
    rfl
  · rintro rfl
    ext S b
    rfl

/-- The incidence law on singleton rectangles supplies the point infomorphism. -/
theorem lift_iff {X : Type u} {U : Type v} {Y : Type w} {V : Type z}
    {M : X → U → Prop} {N : Y → V → Prop} (h : Info (power M) (power N)) :
    (∃ a : PointInfo M N, a.lift = h) ↔
      PointGenerated (onSets h.obj) ∧ PointGenerated (onSets h.attr) := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨(pointGenerated_iff _).mpr ⟨a.obj, (onSets_eq_image_iff _ _).mpr rfl⟩,
      (pointGenerated_iff _).mpr ⟨a.attr, (onSets_eq_image_iff _ _).mpr rfl⟩⟩
  · rintro ⟨ho, ha⟩
    obtain ⟨f, hf⟩ := (pointGenerated_iff _).mp ho
    obtain ⟨g, hg⟩ := (pointGenerated_iff _).mp ha
    have hfo := (onSets_eq_image_iff h.obj f).mp hf
    have hga := (onSets_eq_image_iff h.attr g).mp hg
    -- Restrict the power-context incidence law to the rectangle {x} × {t}.
    have law (x : X) (t : V) : M x (g t) ↔ N (f x) t := by
      have singletonLaw := h.law (fun a ↦ a = x) (fun b ↦ b = t)
      rw [hfo, hga] at singletonLaw
      simpa [power, image, eq_comm] using singletonLaw
    exact ⟨⟨f, g, law⟩, Info.ext hfo.symm hga.symm⟩

/-- Singleton recovery reads the incidence of the underlying point map. -/
theorem recovered_lift {X : Type u} {U : Type v} {Y : Type w} {V : Type z}
    {M : X → U → Prop} {N : Y → V → Prop} (a : PointInfo M N) (x : X) (t : V) :
    (ClassicalBond.recover a.lift.induced).rel x t ↔ N (a.obj x) t := by
  change a.lift.induced.rel.incidence (fun y ↦ y = x) (fun v ↦ v = t) ↔ _
  rw [Info.induced_incidence]
  constructor
  · intro h
    exact h _ ⟨x, rfl, rfl⟩ t rfl
  · intro h y ⟨z, hz, hy⟩ v hv
    subst z
    subst y
    subst v
    exact h

/-- A bond class contains a direct-image lift iff each point fiber has a point witness. -/
theorem represented_iff {X : Type u} {U : Type v} {Y : Type w} {V : Type z}
    {M : X → U → Prop} {N : Y → V → Prop} (K : Bond (power M) (power N)) :
    (∃ a : PointInfo M N, a.lift.induced = K) ↔
      (∀ x, ∃ y, ∀ t, (ClassicalBond.recover K).rel x t ↔ N y t) ∧
      (∀ t, ∃ s, ∀ x, (ClassicalBond.recover K).rel x t ↔ M x s) := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨fun x ↦ ⟨a.obj x, recovered_lift a x⟩,
      fun t ↦ ⟨a.attr t, fun x ↦ (recovered_lift a x t).trans (a.law x t).symm⟩⟩
  · rintro ⟨rows, columns⟩
    choose f hf using rows
    choose g hg using columns
    let a : PointInfo M N := ⟨f, g, fun x t ↦ (hg t x).symm.trans (hf x t)⟩
    have same : ClassicalBond.recover a.lift.induced = ClassicalBond.recover K :=
      ClassicalBond.ext (fun x t ↦ (recovered_lift a x t).trans (hf x t).symm)
    exact ⟨a, (ClassicalBond.lift_recover _).symm.trans
      ((congrArg ClassicalBond.lift same).trans (ClassicalBond.lift_recover _))⟩

end BondChecks.DirectImages

namespace BondChecks.Bond
open CharacterizationsChecks Lean.Order Lean.Order.PartialOrder
open scoped Std.Internal.Order

variable {X : Type u} {U : Type v} {Y : Type w} {V : Type z}
variable [Lean.Order.CompleteLattice X] [Lean.Order.CompleteLattice U]
variable [Lean.Order.CompleteLattice Y] [Lean.Order.CompleteLattice V]
variable {I : Context X U} {J : Context Y V}

/-- A target object has every attribute in the bond row precisely below its representative. -/
theorem closed_object_fiber (R : Bond I J) (a : X) (b : Y) :
    (∀ t, R.rel.incidence a t → J.incidence b t) ↔ b ⊑ R.representative.obj a := by
  rw [show R.representative.obj a = J.G (R.rel.F a) from rfl, ← J.incidence_iff_le_G]
  constructor
  · intro all
    exact all _ ((R.rel.incidence_iff_le_F _ _).mpr rel_refl)
  · intro greatest t member
    exact J.lower_right ((R.rel.incidence_iff_le_F _ _).mp member) greatest

/-- A source attribute shared by the entire bond column lies below its representative. -/
theorem closed_attribute_fiber (R : Bond I J) (v : V) (t : U) :
    (∀ a, R.rel.incidence a v → I.incidence a t) ↔ t ⊑ R.representative.attr v := by
  rw [show R.representative.attr v = I.F (R.rel.G v) from rfl, ← I.incidence_iff_le_F]
  constructor
  · intro all
    exact all _ ((R.rel.incidence_iff_le_G _ _).mpr rel_refl)
  · intro greatest a member
    exact I.lower_left ((R.rel.incidence_iff_le_G _ _).mp member) greatest

end BondChecks.Bond

namespace BondChecks.PolarityFactors
open CharacterizationsChecks Lean.Order CategoryTheory
open BondChecks.Categorical BondChecks.ImageChecks BondChecks.BalancedChecks

variable {X U Y V : Type u} [Lean.Order.CompleteLattice X] [Lean.Order.CompleteLattice U]
variable [Lean.Order.CompleteLattice Y] [Lean.Order.CompleteLattice V]
variable {I : Context X U} {J : Context Y V}

/-- The first copy of the incidence goes from the source to the polarity of R. -/
def first (R : Bond I J) : Bond I R.rel := ⟨R.rel, R.rel.FGF, R.col_closed⟩

/-- The second copy has the same incidence, with different endpoint closures. -/
def second (R : Bond I J) : Bond R.rel J := ⟨R.rel, R.row_closed, R.rel.GFG⟩

theorem through_polarity (R : Bond I J) : Bond.comp (second R) (first R) = R := by
  apply Bond.ext
  intro a t
  rw [Bond.comp_incidence]
  exact (Bond.id R.rel).absorb_left a t

/-- The unique comparison commutes with both the epic and the monic factors. -/
theorem image_comparison (R : Bond I J) :
    ∃! S : ofContext (imageContext R) ≅ ofContext R.rel,
      Bond.comp S.hom (factor R) = first R ∧ Bond.comp (second R) S.hom = inclusion R := by
  apply UniquenessChecks.factorization_unique R (first R) (second R)
  · exact (epic_iff_target_closure _).mpr (fun _ ↦ rfl)
  · exact (monic_iff_source_closure _).mpr (fun _ ↦ rfl)
  · exact through_polarity R

/-- The restricted target incidence is also a bond to the polarity of R.
The two middle contexts have the same closure on their common attribute lattice. -/
noncomputable def toPolarity (R : Bond I J) : Bond (imageContext R) R.rel where
  rel := imageContext R
  row_closed b := (factor_target_closure R _).trans ((imageContext R).FGF b)
  col_closed := (imageContext R).GFG

/-- In the reverse direction the original relation starts at its own polarity. -/
noncomputable def toImage (R : Bond I J) : Bond R.rel (imageContext R) :=
  ⟨R.rel, (factor R).row_closed, R.rel.GFG⟩

/-- The left unit law on incidences, for use when the endpoints of a bond change. -/
theorem left_unit_incidence (P : Bond I J) (a : X) (t : V) :
    J.incidence (J.G (P.rel.F a)) t ↔ P.rel.incidence a t :=
  (Bond.comp_incidence (Bond.id J) P a t).symm.trans (by rw [Bond.id_comp])

/-- Both inverse equations and both triangles in the comparison after Theorem 10.13. -/
theorem comparison_equations (R : Bond I J) :
    Bond.comp (toImage R) (toPolarity R) = Bond.id (imageContext R) ∧
    Bond.comp (toPolarity R) (toImage R) = Bond.id R.rel ∧
    Bond.comp (toPolarity R) (factor R) = first R ∧
    Bond.comp (second R) (toPolarity R) = inclusion R := by
  -- In each composite the second leg has the incidence of the middle context.
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    apply Bond.ext
    intro a t
    rw [Bond.comp_incidence]
  · exact left_unit_incidence (toPolarity R) a t
  · exact left_unit_incidence (toImage R) a t
  · exact left_unit_incidence (factor R) a t
  · exact left_unit_incidence (toPolarity R) a t

/-- The explicit isomorphism characterized by the two triangles in `image_comparison`. -/
noncomputable def polarityIso (R : Bond I J) : ofContext (imageContext R) ≅ ofContext R.rel where
  hom := toPolarity R
  inv := toImage R
  hom_inv_id := (comparison_equations R).1
  inv_hom_id := (comparison_equations R).2.1

end BondChecks.PolarityFactors

namespace BondChecks.ImageChecks.Regression

/-- The image in Table 1 consists of the lower two points of the target chain. -/
theorem three_image_values (b : Three) :
    (∃ z : Image Three.rBond, z.val = b) ↔ b = Three.lo ∨ b = Three.mid := by
  constructor
  · intro h
    cases b with
    | lo => exact Or.inl rfl
    | mid => exact Or.inr rfl
    | hi => exact (image_misses_ambient_top h).elim
  · rintro (rfl | rfl)
    · refine ⟨phi Three.rBond ⟨Three.lo, Three.c_identity _⟩, ?_⟩
      change Three.ctx.G (Three.rBond.rel.F Three.lo) = Three.lo
      rw [Three.r_F, Three.ctx_G]
      rfl
    · refine ⟨phi Three.rBond ⟨Three.mid, Three.c_identity _⟩, ?_⟩
      change Three.ctx.G (Three.rBond.rel.F Three.mid) = Three.mid
      rw [Three.r_F, Three.ctx_G]
      rfl

/-- The comparison in Table 1 cannot come from a bijection on objects.
Any map from the three-point polarity to the image repeats one of its two values. -/
theorem three_no_object_bijection : ¬ Nonempty (Three ≃ Image Three.rBond) := by
  rintro ⟨e⟩
  have values (a : Three) := (three_image_values (e a).val).mp ⟨e a, rfl⟩
  have distinct {a b : Three} (hne : a ≠ b) : (e a).val ≠ (e b).val :=
    fun h ↦ hne (e.injective (Subtype.ext h))
  have lm := distinct (show Three.lo ≠ Three.mid by decide)
  have lh := distinct (show Three.lo ≠ Three.hi by decide)
  have mh := distinct (show Three.mid ≠ Three.hi by decide)
  rcases values Three.lo with l | l <;>
    rcases values Three.mid with m | m <;>
    rcases values Three.hi with h | h <;> simp_all

end BondChecks.ImageChecks.Regression

namespace BondChecks.RestrictionChecks
open CharacterizationsChecks BondChecks.Subcontexts

/-- After Corollary 10.16. The image of a restriction consists of the
ambient closures of the retained objects. The index map may repeat rows. -/
theorem inclusion_image {N Y V : Type u}
    [Lean.Order.CompleteLattice N] [Lean.Order.CompleteLattice Y]
    [Lean.Order.CompleteLattice V] (J : Context Y V) (H : Context N V)
    (e : N → Y) (h : ∀ n t, H.incidence n t ↔ J.incidence (e n) t) :
    imageSet (inclusionBond J H e h) = Set.range (fun n ↦ J.c (e n)) := by
  ext b
  rw [imageSet_iff]
  exact exists_congr fun n ↦ by
    rw [(inclusion_generators J H e h).1 n]
    rfl

end BondChecks.RestrictionChecks

namespace BondChecks.ImageChecks.Regression
open Three CategoryTheory BondChecks.Categorical BondChecks.RestrictionChecks
open BondChecks.Subcontexts

/-- The other bond in Table 1 gives the endpoint restriction as its image.
Thus the inherited order is complete and the restricted incidence is valid. -/
theorem three_endpoint_values (b : Three) :
    b ∈ imageSet qBond ↔ b = lo ∨ b = hi := by
  rw [imageSet_iff]
  constructor
  · rintro ⟨a, rfl⟩
    rw [q_F, ctx_G]
    cases a <;> simp [qF, Three.flip]
  · rintro (rfl | rfl)
    · exact ⟨lo, by rw [q_F, ctx_G]; rfl⟩
    · exact ⟨hi, by rw [q_F, ctx_G]; rfl⟩

/-- The lower pair admits an epic factor, witnessed by the canonical one. -/
theorem three_lower_factor :
    ∃ q : Bond ctx (imageContext rBond),
      Bond.comp (inclusion rBond) q = rBond ∧
      @Epi LatticeContext _ (ofContext ctx)
        (ofContext (imageContext rBond)) q :=
  ⟨factor rBond, factorization rBond, factor_epic rBond⟩

/-- Keeping all three objects gives a factor, but no such factor is epic. -/
theorem three_full_factor :
    let j := inclusionBond ctx ctx id (fun _ _ ↦ Iff.rfl)
    (∃ q : Bond ctx ctx, Bond.comp j q = rBond) ∧
    ∀ q : Bond ctx ctx, Bond.comp j q = rBond →
      ¬ @Epi LatticeContext _ (ofContext ctx) (ofContext ctx) q := by
  dsimp only
  constructor
  · apply (factors_iff rBond ctx id (fun _ _ ↦ Iff.rfl)).mpr
    exact fun b _ ↦ ⟨b, c_identity b⟩
  · intro q hq he
    have eq := (factor_epi_iff rBond ctx id (fun _ _ ↦ Iff.rfl) q hq).mp he
    apply image_misses_ambient_top
    change hi ∈ imageSet rBond
    rw [eq]
    exact ⟨hi, c_identity hi⟩

/-- The endpoint restriction misses the middle value of the object map. -/
theorem three_endpoint_no_factor :
    ¬ ∃ q : Bond ctx (imageContext qBond),
      Bond.comp (inclusion qBond) q = rBond := by
  intro hf
  have sub := (factors_iff rBond (imageContext qBond) Subtype.val
    (imageContext_incidence qBond)).mp hf
  have hm : mid ∈ imageSet rBond := (three_image_values mid).mpr (.inr rfl)
  obtain ⟨z, hz⟩ := sub hm
  have hval : z.val = mid := (c_identity z.val).symm.trans hz
  have bad := (three_endpoint_values mid).mp ⟨z, hval⟩
  simp at bad

end BondChecks.ImageChecks.Regression
