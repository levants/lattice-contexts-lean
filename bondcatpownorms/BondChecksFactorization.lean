module

public import BondChecksCarrierModels
public import Mathlib.CategoryTheory.MorphismProperty.WeakFactorizationSystem

/-!
# Strong uniqueness and the orthogonal epi–mono factorization

The new uniqueness statement quantifies over all bonds satisfying the first
triangle. Arbitrary epic/monic squares have unique diagonal fillers. The
existence of factorizations and Mathlib lifting properties are packaged using
Mathlib's factorization and weak-factorization-system classes; the separately
proved uniqueness of every filler supplies orthogonality.
-/

@[expose] public section

universe u

set_option backward.isDefEq.respectTransparency false

namespace BondChecks.FactorizationChecks
open CharacterizationsChecks Lean.Order Lean.Order.PartialOrder
open BondChecks.ImageChecks BondChecks.UniquenessChecks
open CategoryTheory BondChecks.Categorical

variable {X U Y V Z W : Type u}
variable [Lean.Order.CompleteLattice X] [Lean.Order.CompleteLattice U]
variable [Lean.Order.CompleteLattice Y] [Lean.Order.CompleteLattice V]
variable [Lean.Order.CompleteLattice Z] [Lean.Order.CompleteLattice W]
variable {I : Context X U} {J : Context Y V} {K : Context Z W}

/-- Strong uniqueness: only the first triangle is needed, among all bonds. -/
theorem factorization_unique_bond (R : Bond I J) (e : Bond I K) (Q : Bond K J)
    (he : @Epi LatticeContext.{u} _ (ofContext I) (ofContext K) e)
    (hm : @Mono LatticeContext.{u} _ (ofContext K) (ofContext J) Q)
    (hc : Bond.comp Q e = R) :
    ∃! S : Bond (imageContext R) K, Bond.comp S (factor R) = e := by
  obtain ⟨S, hs, _⟩ := factorization_unique R e Q he hm hc
  refine ⟨S.hom, hs.1, ?_⟩
  intro T ht
  exact (factor_epic R).left_cancellation T S.hom (ht.trans hs.1.symm)

/-- That unique bond is an isomorphism and satisfies the second triangle. -/
theorem comparison_properties (R : Bond I J) (e : Bond I K) (Q : Bond K J)
    (he : @Epi LatticeContext.{u} _ (ofContext I) (ofContext K) e)
    (hm : @Mono LatticeContext.{u} _ (ofContext K) (ofContext J) Q)
    (hc : Bond.comp Q e = R) (S : Bond (imageContext R) K)
    (hs : Bond.comp S (factor R) = e) :
    @IsIso LatticeContext.{u} _ (ofContext (imageContext R)) (ofContext K) S ∧
      Bond.comp Q S = inclusion R := by
  obtain ⟨T, ht, _⟩ := factorization_unique R e Q he hm hc
  have hst : S = T.hom :=
    (factor_epic R).left_cancellation S T.hom (hs.trans ht.1.symm)
  subst S
  exact ⟨inferInstance, ht.2⟩

/-- Compare any two epi–mono factorizations by passing through the canonical one. -/
theorem compare_factorizations {A B C D : LatticeContext.{u}}
    (e₁ : A ⟶ C) (m₁ : C ⟶ B) (e₂ : A ⟶ D) (m₂ : D ⟶ B)
    [Epi e₁] [Mono m₁] [Epi e₂] [Mono m₂] (h : e₁ ≫ m₁ = e₂ ≫ m₂) :
    ∃ S : C ≅ D, e₁ ≫ S.hom = e₂ ∧ S.hom ≫ m₂ = m₁ := by
  let f : Bond A.context B.context := e₁ ≫ m₁
  obtain ⟨S₁, hs₁, _⟩ := factorization_unique f e₁ m₁ inferInstance inferInstance rfl
  obtain ⟨S₂, hs₂, _⟩ := factorization_unique f e₂ m₂ inferInstance inferInstance h.symm
  let k : A ⟶ ofContext (imageContext f) := factor f
  let j : ofContext (imageContext f) ⟶ B := inclusion f
  have h₁ : k ≫ S₁.hom = e₁ := hs₁.1
  have h₂ : k ≫ S₂.hom = e₂ := hs₂.1
  have hj₁ : S₁.hom ≫ m₁ = j := hs₁.2
  have hj₂ : S₂.hom ≫ m₂ = j := hs₂.2
  refine ⟨S₁.symm ≪≫ S₂, ?_, ?_⟩
  · change e₁ ≫ (S₁.inv ≫ S₂.hom) = e₂
    rw [← h₁, Category.assoc, S₁.hom_inv_id_assoc]
    exact h₂
  · change (S₁.inv ≫ S₂.hom) ≫ m₂ = m₁
    rw [Category.assoc, hj₂, ← hj₁, ← Category.assoc, S₁.inv_hom_id, Category.id_comp]

/-- The full unique diagonal property, with no extra limit assumptions. -/
theorem diagonal_unique {A B C D : LatticeContext.{u}}
    (e : A ⟶ B) (m : C ⟶ D) [Epi e] [Mono m]
    (a : A ⟶ C) (b : B ⟶ D) (h : a ≫ m = e ≫ b) :
    ∃! d : B ⟶ C, e ≫ d = a ∧ d ≫ m = b := by
  let ia : A ⟶ ofContext (imageContext a) := factor a
  let ma : ofContext (imageContext a) ⟶ C := inclusion a
  let ib : B ⟶ ofContext (imageContext b) := factor b
  let mb : ofContext (imageContext b) ⟶ D := inclusion b
  have ha : ia ≫ ma = a := factorization a
  have hb : ib ≫ mb = b := factorization b
  have : Epi ia := factor_epic a
  have : Mono ma := inclusion_monic a
  have : Epi ib := factor_epic b
  have : Mono mb := inclusion_monic b
  have hc : ia ≫ (ma ≫ m) = (e ≫ ib) ≫ mb := by
    rw [← Category.assoc, ha, h, Category.assoc, hb]
  obtain ⟨S, hs, ht⟩ := compare_factorizations ia (ma ≫ m) (e ≫ ib) mb hc
  let d : B ⟶ C := ib ≫ S.inv ≫ ma
  have hd₁ : e ≫ d = a := by
    change e ≫ (ib ≫ S.inv ≫ ma) = a
    rw [← Category.assoc, ← hs, Category.assoc, S.hom_inv_id_assoc]
    exact ha
  have hd₂ : d ≫ m = b := by
    change (ib ≫ S.inv ≫ ma) ≫ m = b
    rw [Category.assoc, Category.assoc, ← ht, S.inv_hom_id_assoc]
    exact hb
  refine ⟨d, ⟨hd₁, hd₂⟩, ?_⟩
  intro d' hd'
  exact (cancel_epi e).mp (hd'.1.trans hd₁.symm)

instance epiMonoHasFactorization : MorphismProperty.HasFactorization
    (MorphismProperty.epimorphisms LatticeContext.{u})
    (MorphismProperty.monomorphisms LatticeContext.{u}) where
  nonempty_mapFactorizationData f := ⟨{
    Z := ofContext (imageContext f)
    i := factor f
    p := inclusion f
    fac := factorization f
    hi := factor_epic f
    hp := inclusion_monic f }⟩

theorem epi_mono_lifting {A B C D : LatticeContext.{u}}
    (e : A ⟶ B) (m : C ⟶ D) [Epi e] [Mono m] : HasLiftingProperty e m where
  sq_hasLift {a} {b} sq := by
    obtain ⟨d, hd, _⟩ := diagonal_unique e m a b sq.w
    exact CommSq.HasLift.mk' { l := d, fac_left := hd.1, fac_right := hd.2 }

instance epiMonoWeakFactorization : MorphismProperty.IsWeakFactorizationSystem
    (MorphismProperty.epimorphisms LatticeContext.{u})
    (MorphismProperty.monomorphisms LatticeContext.{u}) :=
  MorphismProperty.IsWeakFactorizationSystem.mk' _ _ (fun e m he hm ↦ by
    have : Epi e := he
    have : Mono m := hm
    exact epi_mono_lifting e m)

end BondChecks.FactorizationChecks

namespace BondChecks.RestrictionChecks
open CharacterizationsChecks Lean.Order Lean.Order.PartialOrder
open BondChecks.Subcontexts

variable {X U M : Type u}
variable [Lean.Order.CompleteLattice X] [Lean.Order.CompleteLattice U]
variable [Lean.Order.CompleteLattice M]

/-- The exact restriction is a context iff its joins have the same ambient F-values.
The statement includes empty families and does not assume ambient join preservation. -/
theorem restriction_join_criterion (I : Context X U) (e : M → X) (he : monotone e) :
    (∃ J : Context M U, ∀ a t, J.incidence a t ↔ I.incidence (e a) t) ↔
      ∀ S : M → Prop, I.F (e (Sup S)) = I.F (Sup (image e S)) := by
  constructor
  · intro ⟨J, hj⟩ S
    apply rel_antisymm
    · apply I.F_antitone
      exact Lean.Order.sup_le _ (fun _ ⟨a, ha, ht⟩ ↦ ht ▸ he _ _ (Lean.Order.le_sup S ha))
    · apply (I.incidence_iff_le_F _ _).mp
      apply (hj _ _).mp
      apply J.join_left S
      intro a ha
      apply (hj _ _).mpr
      apply I.lower_left (Lean.Order.le_sup (image e S) ⟨a, ha, rfl⟩)
      exact (I.incidence_iff_le_F _ _).mpr rel_refl
  · intro h
    have hj : ∀ S t, (∀ a, S a → I.incidence (e a) t) →
        I.incidence (e (Sup S)) t := by
      intro S t hs
      apply (I.incidence_iff_le_F _ _).mpr
      rw [h S]
      apply (I.incidence_iff_le_F _ _).mp
      exact I.join_left _ t (fun _ ⟨a, ha, heq⟩ ↦ heq ▸ hs a ha)
    exact ⟨restrictObject I e he hj, fun _ _ ↦ Iff.rfl⟩

end BondChecks.RestrictionChecks

namespace BondChecks.FactorizationChecks
open CharacterizationsChecks CategoryTheory BondChecks.Categorical
open BondChecks.ImageChecks BondChecks.RestrictionChecks

/-! ## Testing factorization through any monic (Section 10.3)

First express the subobject comparison by a diagonal. Then use the
concrete carrier of the second image to decide whether the diagonal
exists. The two sources may have unrelated attribute lattices.
-/

variable {A B C : LatticeContext.{u}}

/-- The image is the least subobject through which the bond factors.
The diagonal is unique even if only its composite with the monic is fixed. -/
theorem image_least (R : A ⟶ B) (m : C ⟶ B) [Mono m] (q : A ⟶ C)
    (hq : q ≫ m = R) :
    ∃! d : ofContext (imageContext R) ⟶ C, d ≫ m = inclusion R := by
  let p : A ⟶ ofContext (imageContext R) := factor R
  let j : ofContext (imageContext R) ⟶ B := inclusion R
  have hp : Epi p := factor_epic R
  have h : p ≫ j = R := factorization R
  obtain ⟨d, hd, _⟩ := diagonal_unique p m q j (hq.trans h.symm)
  exact ⟨d, hd.2, fun _ ht ↦ (cancel_mono m).mp (ht.trans hd.2.symm)⟩

/-- The objects of the image context are already closed in the target. -/
theorem closed_image_range (m : C ⟶ B) :
    Set.range (fun b : Image m ↦ B.context.c b.val) = imageSet m := by
  change Set.range (fun b : Image m ↦ B.context.c b.val) =
    Set.range (fun b : Image m ↦ b.val)
  exact congrArg Set.range (funext (image_closed m))

/-- For a monic m, factoring through m is equivalent to containment of
the two images as subsets of the original target object lattice. -/
theorem factors_through_mono_iff (R : A ⟶ B) (m : C ⟶ B) [hm : Mono m] :
    (∃ q : A ⟶ C, q ≫ m = R) ↔ imageSet R ⊆ imageSet m := by
  let p : C ⟶ ofContext (imageContext m) := factor m
  let j : ofContext (imageContext m) ⟶ B := inclusion m
  have hp : IsIso p := factor_isIso_of_monic m hm
  have h : p ≫ j = m := factorization m
  have htest : (∃ q : A ⟶ ofContext (imageContext m), q ≫ j = R) ↔
      imageSet R ⊆ imageSet m := by
    rw [← closed_image_range m]
    exact factors_iff R (imageContext m) Subtype.val (imageContext_incidence m)
  rw [← htest]
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨q ≫ p, by rw [Category.assoc, h, hq]⟩
  · rintro ⟨q, hq⟩
    have hj : inv p ≫ m = j := by
      apply (cancel_epi p).mp
      rw [IsIso.hom_inv_id_assoc, h]
    exact ⟨q ≫ inv p, by rw [Category.assoc, hj, hq]⟩

/-- Passing to the image context of m preserves and reflects epicity
of the first factor, since p is an isomorphism. -/
theorem mono_factor_epi_iff (R : A ⟶ B) (m : C ⟶ B) [hm : Mono m]
    (q : A ⟶ C) (hq : q ≫ m = R) :
    Epi q ↔ imageSet R = imageSet m := by
  let p : C ⟶ ofContext (imageContext m) := factor m
  let j : ofContext (imageContext m) ⟶ B := inclusion m
  have hp : IsIso p := factor_isIso_of_monic m hm
  have h : p ≫ j = m := factorization m
  have hq' : (q ≫ p) ≫ j = R := by rw [Category.assoc, h, hq]
  rw [← epi_comp_iff_of_isIso q p, ← closed_image_range m]
  exact factor_epi_iff R (imageContext m) Subtype.val (imageContext_incidence m)
    (q ≫ p) hq'

end BondChecks.FactorizationChecks

namespace BondChecks.SupComparison
open CharacterizationsChecks CategoryTheory BondChecks.Categorical
open BondChecks.BalancedChecks BondChecks.RestrictionChecks

/-! ## The comparison with Sup after Corollary 10.16

In Sup, an injective map reflects the join equation for a proposed
factor. The last three lemmas relate the actual equivalence functor
to the concrete subsets used for the bond criterion.
-/

/-- The range test for an injective join-preserving map, including empty joins. -/
theorem factors_through_injective_iff {X Y Z : Type u}
    [Lean.Order.CompleteLattice X] [Lean.Order.CompleteLattice Y]
    [Lean.Order.CompleteLattice Z] (f : X → Y) (i : Z → Y)
    (hf : PreservesJoins f) (hi : PreservesJoins i) (hinj : Function.Injective i) :
    (∃ g : X → Z, PreservesJoins g ∧ ∀ x, i (g x) = f x) ↔
      Set.range f ⊆ Set.range i := by
  constructor
  · rintro ⟨g, _, hg⟩ _ ⟨x, rfl⟩
    exact ⟨g x, hg x⟩
  · intro h
    have hx : ∀ x, ∃ z, i z = f x := fun x ↦ h ⟨x, rfl⟩
    choose g hg using hx
    refine ⟨g, ?_, hg⟩
    intro S
    apply hinj
    rw [hg, hf S, hi (image g S)]
    apply sup_congr
    intro y
    constructor
    · rintro ⟨x, hs, rfl⟩
      exact ⟨g x, ⟨x, hs, rfl⟩, hg x⟩
    · rintro ⟨_, ⟨x, hs, rfl⟩, he⟩
      exact ⟨x, hs, (hg x).symm.trans he⟩

variable {A B : LatticeContext.{u}}

/-- On closed extents the equivalence gives precisely the bond's left adjoint. -/
theorem sup_map (R : A ⟶ B) (a : A.context.Extent) :
    (bondSupEquivalence.functor.map R).val a = bondLeft R a :=
  Subtype.ext (bondConcept_object_component R a)

/-- Forgetting the closedness proof gives the image inside the target lattice. -/
theorem sup_image (R : A ⟶ B) :
    Set.range (fun a : A.context.Extent ↦
      ((bondSupEquivalence.functor.map R).val a).val) = imageSet R := by
  ext b
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨⟨_, a, congrArg Subtype.val (sup_map R a).symm⟩, rfl⟩
  · rintro ⟨⟨b, a, ha⟩, rfl⟩
    exact ⟨a, (congrArg Subtype.val (sup_map R a)).trans ha⟩

/-- The object map of a monic is injective on closed extents.
Applying the right adjoint recovers the input by the monic closure test. -/
theorem sup_map_injective (m : A ⟶ B) [hm : Mono m] :
    Function.Injective (bondSupEquivalence.functor.map m).val := by
  have recover (a : A.context.Extent) :
      (bondRight m (bondLeft m a)).val = a.val := by
    change m.rel.G (B.context.d (m.rel.F a.val)) = a.val
    rw [m.row_closed]
    exact ((monic_iff_source_closure m).mp hm a.val).trans a.property
  intro a b hab
  rw [sup_map, sup_map] at hab
  apply Subtype.ext
  exact (recover a).symm.trans ((congrArg (fun x ↦ (bondRight m x).val) hab).trans (recover b))

end BondChecks.SupComparison
