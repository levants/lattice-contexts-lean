module

public import BondChecksBalanced

/-!
# The closed-extent image and the epi–mono factorization of a bond

The image carries its inherited order and all joins, including the empty join.
Its meets are internal greatest lower bounds; ambient meets are not assumed.
The restricted context, both factor bonds, their categorical properties, and
the isomorphism for a monic input are constructed on these actual carriers.
-/

@[expose] public section

universe u v w x

namespace BondChecks.ImageChecks
open CharacterizationsChecks Lean.Order Lean.Order.PartialOrder
open Lean.Order.CompleteLattice BondChecks.Subcontexts

variable {X : Type u} {U : Type v} {Y : Type w} {V : Type x}
variable [Lean.Order.CompleteLattice X] [Lean.Order.CompleteLattice U]
variable [Lean.Order.CompleteLattice Y] [Lean.Order.CompleteLattice V]
variable {I : Context X U} {J : Context Y V}

/-- The literal image in the target object carrier of the full closed-extent lattice. -/
def Image (R : Bond I J) := {b : Y // ∃ a : I.Extent, (bondLeft R a).val = b}

instance (R : Bond I J) : Lean.Order.PartialOrder (Image R) where
  rel a b := a.val ⊑ b.val
  rel_refl := rel_refl
  rel_trans := rel_trans
  rel_antisymm h k := Subtype.ext (rel_antisymm h k)

noncomputable def phi (R : Bond I J) (a : I.Extent) : Image R :=
  ⟨(bondLeft R a).val, ⟨a, rfl⟩⟩

theorem image_closed (R : Bond I J) (b : Image R) : J.c b.val = b.val := by
  obtain ⟨a, ha⟩ := b.property
  exact ha ▸ (bondLeft R a).property

noncomputable def psi (R : Bond I J) (b : Image R) : I.Extent :=
  bondRight R ⟨b.val, image_closed R b⟩

/-- The author's two comparison directions, with both maps now well typed. -/
theorem image_adjunction (R : Bond I J) : Adjunction (phi R) (psi R) := by
  intro a b
  exact bond_concept_adjunction R a ⟨b.val, image_closed R b⟩

theorem image_mono (R : Bond I J) : monotone (phi R) ∧ monotone (psi R) :=
  adjunction_mono (image_adjunction R)

/-- Construct joins by lifting all image elements in the family to source extents. -/
noncomputable instance imageLattice (R : Bond I J) : Lean.Order.CompleteLattice (Image R) where
  toPartialOrder := inferInstance
  has_sup S := by
    let T : I.Extent → Prop := fun a ↦ ∃ b : Image R, S b ∧ (bondLeft R a).val = b.val
    refine ⟨phi R (Sup T), ?_⟩
    intro b
    constructor
    · intro h z hz
      obtain ⟨a, ha⟩ := z.property
      have ht : T a := ⟨z, hz, ha⟩
      have hf := (image_mono R).1 _ _ (le_sup T ht)
      change (bondLeft R a).val ⊑ (phi R (Sup T)).val at hf
      change z.val ⊑ b.val
      exact rel_trans (ha ▸ hf) h
    · intro h
      apply (image_adjunction R _ b).mpr
      apply sup_le T
      intro a ⟨z, hz, ha⟩
      apply (image_adjunction R a b).mp
      change (bondLeft R a).val ⊑ b.val
      exact ha ▸ h z hz

/-- Image joins are the joins of the same elements in the closed-extent lattice. -/
theorem image_sup_val (R : Bond I J) (S : Image R → Prop) :
    (Sup S).val = J.c (Sup (image (fun b : Image R ↦ b.val) S)) := by
  apply rel_antisymm
  · let T : I.Extent → Prop := fun a ↦ ∃ b : Image R, S b ∧ (bondLeft R a).val = b.val
    have hu : Sup S ⊑ phi R (Sup T) := by
      apply sup_le S
      intro b hb
      obtain ⟨a, he⟩ := b.property
      have ht : T a := ⟨b, hb, he⟩
      have hm := (image_mono R).1 _ _ (le_sup T ht)
      change (bondLeft R a).val ⊑ (phi R (Sup T)).val at hm
      change b.val ⊑ (phi R (Sup T)).val
      exact he ▸ hm
    have hc : (bondLeft R (Sup T)).val ⊑ J.c (Sup (image (fun b : Image R ↦ b.val) S)) := by
      let d : J.Extent :=
        ⟨J.c (Sup (image (fun b : Image R ↦ b.val) S)), J.c_closure.idem _⟩
      apply (bond_concept_adjunction R (Sup T) d).mpr
      apply sup_le T
      intro a ⟨b, hb, he⟩
      apply (bond_concept_adjunction R a d).mp
      change (bondLeft R a).val ⊑ J.c _
      exact he ▸ rel_trans (le_sup _ ⟨b, hb, rfl⟩) (J.le_c _)
    exact rel_trans hu hc
  · apply (J.c_closure.le_closed_iff (image_closed R (Sup S))).mpr
    exact sup_le _ (fun _ ⟨b, hb, he⟩ ↦ he ▸ le_sup S hb)

/-- Meets are joins of image lower bounds, not ambient meets. -/
theorem image_inf_formula (R : Bond I J) (S : Image R → Prop) :
    Inf S = Sup (fun a ↦ ∀ b, S b → a ⊑ b) := rfl

theorem phi_preservesJoins (R : Bond I J) : PreservesJoins (phi R) :=
  adjunction_preservesJoins (image_adjunction R)

/-- The proposed column generator lies in the image because bond columns are closed. -/
noncomputable def column (R : Bond I J) (t : V) : Image R :=
  phi R ⟨R.rel.G t, R.col_closed t⟩

/-- Every image element below the ambient column lies below the proposed generator. -/
theorem image_column_iff (R : Bond I J) (b : Image R) (t : V) :
    J.incidence b.val t ↔ b ⊑ column R t := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := b.property
    have hb : (bondLeft R a).val ⊑ J.G t := ha ▸ (J.incidence_iff_le_G _ _).mp h
    have he := (bond_concept_adjunction R a ⟨J.G t, J.GFG t⟩).mp hb
    change a.val ⊑ R.rel.G (J.d t) at he
    rw [R.G_absorb] at he
    have hm := (image_mono R).1 a ⟨R.rel.G t, R.col_closed t⟩ he
    change (bondLeft R a).val ⊑ (column R t).val at hm
    change b.val ⊑ (column R t).val
    exact ha ▸ hm
  · intro h
    apply (J.incidence_iff_le_G _ _).mpr
    exact rel_trans h (J.G_antitone (R.rel.le_d t))

/-- Both principal generators construct the exact restricted incidence context. -/
noncomputable def imageContext (R : Bond I J) : Context (Image R) V :=
  Context.ofGalois (fun b ↦ J.F b.val) (column R)
    (fun b t ↦ (J.incidence_iff_le_F _ _).symm.trans (image_column_iff R b t))

theorem imageContext_incidence (R : Bond I J) (b : Image R) (t : V) :
    (imageContext R).incidence b t ↔ J.incidence b.val t :=
  (image_column_iff R b t).symm

theorem imageContext_F (R : Bond I J) (b : Image R) :
    (imageContext R).F b = J.F b.val := Context.ofGalois_F ..

theorem imageContext_G (R : Bond I J) (t : V) :
    (imageContext R).G t = column R t := Context.ofGalois_G ..

/-- The monic factor is literally the restricted target incidence. -/
noncomputable def inclusion (R : Bond I J) : Bond (imageContext R) J :=
  inclusionBond J (imageContext R) Subtype.val (imageContext_incidence R)

/-- The epic factor has the original bond relation on the original source carriers. -/
noncomputable def factor (R : Bond I J) : Bond I (imageContext R) where
  rel := R.rel
  row_closed a := by
    change (imageContext R).F ((imageContext R).G (R.rel.F a)) = R.rel.F a
    rw [imageContext_G, imageContext_F]
    change J.F (J.G (R.rel.F (R.rel.G (R.rel.F a)))) = R.rel.F a
    rw [R.rel.FGF]
    exact R.row_closed a
  col_closed := R.col_closed

/-- The attribute closure computation in the epic-factor proof. -/
theorem factor_target_closure (R : Bond I J) (t : V) :
    (factor R).rel.d t = (imageContext R).d t := by
  change R.rel.F (R.rel.G t) = (imageContext R).F ((imageContext R).G t)
  rw [imageContext_G, imageContext_F]
  exact (R.row_closed (R.rel.G t)).symm

theorem factorization (R : Bond I J) : Bond.comp (inclusion R) (factor R) = R := by
  apply Bond.ext
  intro a t
  rw [Bond.comp_incidence, (inclusion R).rel.incidence_iff_le_F]
  change t ⊑ (imageContext R).d (R.rel.F a) ↔ R.rel.incidence a t
  have hr := (factor R).row_closed a
  change (imageContext R).d (R.rel.F a) = R.rel.F a at hr
  rw [hr]
  exact (R.rel.incidence_iff_le_F a t).symm

section
variable {X U Y V : Type u}
variable [Lean.Order.CompleteLattice X] [Lean.Order.CompleteLattice U]
variable [Lean.Order.CompleteLattice Y] [Lean.Order.CompleteLattice V]
variable {I : Context X U} {J : Context Y V}
open CategoryTheory BondChecks.Categorical BondChecks.BalancedChecks BondChecks.Monics

theorem inclusion_monic (R : Bond I J) :
    @Mono LatticeContext.{u} _ (ofContext (imageContext R)) (ofContext J) (inclusion R) :=
  inclusion_mono J (imageContext R) Subtype.val (imageContext_incidence R)

theorem factor_epic (R : Bond I J) :
    @Epi LatticeContext.{u} _ (ofContext I) (ofContext (imageContext R)) (factor R) :=
  (epic_iff_target_closure (factor R)).mpr (factor_target_closure R)

theorem factor_monic_of_monic (R : Bond I J)
    (hm : @Mono LatticeContext.{u} _ (ofContext I) (ofContext J) R) :
    @Mono LatticeContext.{u} _ (ofContext I) (ofContext (imageContext R)) (factor R) where
  right_cancellation {Z} Q₁ Q₂ h := by
    apply hm.right_cancellation Q₁ Q₂
    let P₁ : Bond Z.context I := Q₁
    let P₂ : Bond Z.context I := Q₂
    have hc := congrArg (fun P : Bond Z.context (imageContext R) ↦
      Bond.comp (inclusion R) P) h
    change Bond.comp (inclusion R) (Bond.comp (factor R) P₁) =
      Bond.comp (inclusion R) (Bond.comp (factor R) P₂) at hc
    rw [Bond.assoc, Bond.assoc, factorization] at hc
    exact hc

theorem factor_isIso_of_monic (R : Bond I J)
    (hm : @Mono LatticeContext.{u} _ (ofContext I) (ofContext J) R) :
    @IsIso LatticeContext.{u} _ (ofContext I) (ofContext (imageContext R)) (factor R) :=
  isIso_of_monic_epic (factor R) (factor_monic_of_monic R hm) (factor_epic R)

/-- An epic composite makes its image inclusion epic, by direct precomposition. -/
theorem inclusion_epic_of_epic (R : Bond I J)
    (he : @Epi LatticeContext.{u} _ (ofContext I) (ofContext J) R) :
    @Epi LatticeContext.{u} _ (ofContext (imageContext R)) (ofContext J) (inclusion R) where
  left_cancellation {Z} Q₁ Q₂ h := by
    apply he.left_cancellation Q₁ Q₂
    let P₁ : Bond J Z.context := Q₁
    let P₂ : Bond J Z.context := Q₂
    have hc := congrArg (fun P : Bond (imageContext R) Z.context ↦
      Bond.comp P (factor R)) h
    change Bond.comp (Bond.comp P₁ (inclusion R)) (factor R) =
      Bond.comp (Bond.comp P₂ (inclusion R)) (factor R) at hc
    rw [← Bond.assoc, ← Bond.assoc, factorization] at hc
    exact hc

/-- The final corollary: an epic input has an isomorphic image inclusion. -/
theorem inclusion_isIso_of_epic (R : Bond I J)
    (he : @Epi LatticeContext.{u} _ (ofContext I) (ofContext J) R) :
    @IsIso LatticeContext.{u} _ (ofContext (imageContext R)) (ofContext J) (inclusion R) :=
  isIso_of_monic_epic (inclusion R) (inclusion_monic R) (inclusion_epic_of_epic R he)

end

namespace Regression

/-- The two-endpoint complete sublattice is not stable under the proposed right map. -/
theorem right_map_escapes_two_endpoint_sublattice :
    Three.qBond.rel.G (Three.ctx.F Three.lo) = Three.mid ∧
      Three.mid ≠ Three.lo ∧ Three.mid ≠ Three.hi := by
  constructor
  · calc
      _ = Three.rF (Three.ctx.F Three.lo) := Bond.ofGalois_G ..
      _ = Three.mid := by rw [Three.ctx_F]; rfl
  · exact ⟨by decide, by decide⟩

/-- A canonical image can miss the ambient top, so it is not an ambient complete sublattice. -/
theorem image_misses_ambient_top : ¬ ∃ b : Image Three.rBond, b.val = Three.hi := by
  intro ⟨b, hb⟩
  obtain ⟨a, ha⟩ := b.property
  change Three.ctx.G (Three.rBond.rel.F a.val) = b.val at ha
  rw [hb, Three.r_F, Three.ctx_G] at ha
  cases hv : a.val <;> simp [hv, Three.rF, Three.flip] at ha

end Regression
end BondChecks.ImageChecks

namespace BondChecks.RestrictionChecks
open CharacterizationsChecks Lean.Order.PartialOrder CategoryTheory
open BondChecks.ImageChecks BondChecks.Subcontexts BondChecks.Categorical
open BondChecks.BalancedChecks

/-! ## Factoring through an object restriction (Corollary 10.15)

The restriction has all target attributes. The map e plays the role of
the inclusion of its object carrier. Only the incidence equation is needed,
so even different objects with the same ambient closure cause no problem.
-/

variable {X U Y V N : Type u}
variable [Lean.Order.CompleteLattice X] [Lean.Order.CompleteLattice U]
variable [Lean.Order.CompleteLattice Y] [Lean.Order.CompleteLattice V]
variable [Lean.Order.CompleteLattice N]
variable {I : Context X U} {J : Context Y V}

/-- The image as a subset of the target, forgetting its bundled carrier. -/
def imageSet (R : Bond I J) : Set Y := Set.range (fun b : Image R ↦ b.val)

/-- Closing the input leaves its row unchanged, so all inputs give the same image. -/
theorem imageSet_iff (R : Bond I J) (b : Y) :
    b ∈ imageSet R ↔ ∃ a, J.G (R.rel.F a) = b := by
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨a, ha⟩ := z.property
    exact ⟨a.val, ha⟩
  · rintro ⟨a, rfl⟩
    refine ⟨phi R ⟨I.c a, I.c_closure.idem a⟩, ?_⟩
    exact congrArg J.G (R.F_absorb a)

variable (R : Bond I J) (H : Context N V) (e : N → Y)
variable (h : ∀ n t, H.incidence n t ↔ J.incidence (e n) t)
include h

/-- Equality of row generators is precisely agreement after ambient closure. -/
theorem row_iff (a : X) (n : N) :
    H.F n = R.rel.F a ↔ J.c (e n) = J.G (R.rel.F a) := by
  rw [show H.F n = J.F (e n) from sup_congr (h n)]
  constructor
  · exact fun he ↦ congrArg J.G he
  · intro he
    exact (J.FGF (e n)).symm.trans ((congrArg J.F he).trans (R.row_closed a))

/-- An inclusion of closed images is a row-by-row realization condition. -/
theorem subset_iff_rows :
    imageSet R ⊆ Set.range (fun n ↦ J.c (e n)) ↔ ∀ a, ∃ n, H.F n = R.rel.F a := by
  constructor
  · intro hs a
    obtain ⟨n, hn⟩ := hs ((imageSet_iff R _).mpr ⟨a, rfl⟩)
    exact ⟨n, (row_iff R H e h a n).mpr hn⟩
  · intro hr b hb
    obtain ⟨a, rfl⟩ := (imageSet_iff R b).mp hb
    obtain ⟨n, hn⟩ := hr a
    exact ⟨n, (row_iff R H e h a n).mp hn⟩

/-- Postcomposition with the restriction leaves the incoming relation unchanged. -/
theorem factor_relation (Q : Bond I H) (hq : Bond.comp (inclusionBond J H e h) Q = R) :
    Q.rel = R.rel := by
  rw [← hq]
  exact context_ext (fun a t ↦ (inclusion_postcompose J H e h Q a t).symm)

/-- An actual factor exists exactly when the restricted rows realize the image. -/
theorem factors_iff :
    (∃ Q : Bond I H, Bond.comp (inclusionBond J H e h) Q = R) ↔
      imageSet R ⊆ Set.range (fun n ↦ J.c (e n)) := by
  rw [subset_iff_rows R H e h]
  constructor
  · rintro ⟨Q, hq⟩ a
    rw [← factor_relation R H e h Q hq]
    exact ⟨H.G (Q.rel.F a), Q.row_closed a⟩
  · intro hr
    have hc : ∀ a, H.d (R.rel.F a) = R.rel.F a := by
      intro a
      obtain ⟨n, hn⟩ := hr a
      rw [← hn]
      exact H.FGF n
    let Q : Bond I H := ⟨R.rel, hc, R.col_closed⟩
    exact ⟨Q, Bond.ext (inclusion_postcompose J H e h Q)⟩

/-- The factor is epic exactly when the two closed images agree. -/
theorem factor_epi_iff (Q : Bond I H) (hq : Bond.comp (inclusionBond J H e h) Q = R) :
    @Epi LatticeContext.{u} _ (ofContext I) (ofContext H) Q ↔
      imageSet R = Set.range (fun n ↦ J.c (e n)) := by
  have he := factor_relation R H e h Q hq
  rw [epic_iff_target_closure, he]
  constructor
  · intro hc
    apply Set.Subset.antisymm ((factors_iff R H e h).mp ⟨Q, hq⟩)
    rintro _ ⟨n, rfl⟩
    refine (imageSet_iff R _).mpr ⟨R.rel.G (H.F n), ?_⟩
    exact ((row_iff R H e h _ n).mp ((hc (H.F n)).trans (H.FGF n)).symm).symm
  · intro hs t
    -- Each closure is below the other because the other value is fixed.
    have hclosed : H.d (R.rel.d t) = R.rel.d t := by
      rw [← he]
      exact Q.row_closed _
    obtain ⟨a, ha⟩ := (imageSet_iff R _).mp (hs.symm ▸
      (show J.c (e (H.G t)) ∈ Set.range (fun n ↦ J.c (e n)) from ⟨_, rfl⟩))
    have hfixed : R.rel.d (H.d t) = H.d t := by
      change R.rel.d (H.F (H.G t)) = H.F (H.G t)
      rw [(row_iff R H e h a _).mpr ha.symm]
      exact R.rel.FGF a
    exact rel_antisymm ((R.rel.d_closure.le_closed_iff hfixed).mpr (H.le_d t))
      ((H.d_closure.le_closed_iff hclosed).mpr (R.rel.le_d t))

/-- Among restrictions to closed objects every factorization contains the image. -/
theorem least_closed (hc : ∀ n, J.c (e n) = e n) (Q : Bond I H)
    (hq : Bond.comp (inclusionBond J H e h) Q = R) : imageSet R ⊆ Set.range e := by
  have hs := (factors_iff R H e h).mp ⟨Q, hq⟩
  rwa [show (fun n ↦ J.c (e n)) = e from funext hc] at hs

end BondChecks.RestrictionChecks

namespace BondChecks.RestrictionChecks
open BondChecks.Categorical BondChecks.Subcontexts
open scoped Std.Internal.Order

/-- Total incidence on two two-element chains, as after Proposition 7.9. -/
def fullTarget := totalContext (A := Unit → Prop) (B := Unit → Prop)

/-- Keep just the bottom object. Predicates on the empty type form a singleton. -/
def bottomRestriction := totalContext (A := Empty → Prop) (B := Unit → Prop)

/-- The unique object of the restriction represents the empty subset. -/
def bottomObject (_ : Empty → Prop) : Unit → Prop := fun _ ↦ False

/-- Taking the same incidence on the single retained row. -/
theorem bottom_incidence (n : Empty → Prop) (v : Unit → Prop) :
    bottomRestriction.incidence n v ↔ fullTarget.incidence (bottomObject n) v := Iff.rfl

/-- Literal containment fails for a nonclosed restriction even with an epic factor. -/
theorem bottom_restriction_example :
    imageSet (Bond.id fullTarget) = {(fun _ : Unit ↦ True)} ∧
    ¬ imageSet (Bond.id fullTarget) ⊆ Set.range bottomObject ∧
    ∃ Q : Bond fullTarget bottomRestriction,
      Bond.comp (inclusionBond fullTarget bottomRestriction bottomObject bottom_incidence) Q =
        Bond.id fullTarget ∧
      @CategoryTheory.Epi LatticeContext.{0} _ (ofContext fullTarget)
        (ofContext bottomRestriction) Q := by
  have top (a : Unit → Prop) : fullTarget.c a = (fun _ ↦ True) := total_identity_top a
  have him : imageSet (Bond.id fullTarget) = {(fun _ : Unit ↦ True)} := by
    ext b
    rw [imageSet_iff]
    constructor
    · rintro ⟨a, rfl⟩
      exact top a
    · intro hb
      exact ⟨b, (top b).trans (Eq.symm hb)⟩
  refine ⟨him, ?_, ?_⟩
  · intro hs
    rw [him] at hs
    obtain ⟨n, hn⟩ := hs (Set.mem_singleton _)
    exact (congrFun hn ()).mpr trivial
  · have he : imageSet (Bond.id fullTarget) =
        Set.range (fun n ↦ fullTarget.c (bottomObject n)) := by
      rw [him]
      ext b
      constructor
      · intro hb
        exact ⟨fun _ ↦ False, (top _).trans (Eq.symm hb)⟩
      · rintro ⟨n, rfl⟩
        exact top _
    obtain ⟨Q, hq⟩ := (factors_iff (Bond.id fullTarget) bottomRestriction bottomObject
      bottom_incidence).mpr he.subset
    exact ⟨Q, hq, (factor_epi_iff _ _ _ bottom_incidence Q hq).mpr he⟩

end BondChecks.RestrictionChecks
