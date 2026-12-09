module

public import BondChecksImage

/-!
# Uniqueness of the explicit epi–mono factorization

An alternative monic factor is first replaced by its canonical image inclusion.
Epicity of its preceding factor identifies the two target closures, hence the
image carriers. The comparison bond is an isomorphism, and cancellation proves
uniqueness of the comparison with the alternative intermediate context.
-/

@[expose] public section

universe u

namespace BondChecks.UniquenessChecks
open CharacterizationsChecks Lean.Order Lean.Order.PartialOrder
open BondChecks.ImageChecks BondChecks.Subcontexts BondChecks.BalancedChecks
open CategoryTheory BondChecks.Categorical

variable {X U Y V Z W : Type u}
variable [Lean.Order.CompleteLattice X] [Lean.Order.CompleteLattice U]
variable [Lean.Order.CompleteLattice Y] [Lean.Order.CompleteLattice V]
variable [Lean.Order.CompleteLattice Z] [Lean.Order.CompleteLattice W]
variable {I : Context X U} {J : Context Y V} {K : Context Z W}

/-- Precomposing with an epic bond leaves the induced target closure unchanged. -/
theorem composite_target_closure (e : Bond I K) (Q : Bond K J)
    (he : @Epi LatticeContext.{u} _ (ofContext I) (ofContext K) e) (t : V) :
    (Bond.comp Q e).rel.d t = Q.rel.d t := by
  change (Bond.comp Q e).rel.F ((Bond.comp Q e).rel.G t) = Q.rel.F (Q.rel.G t)
  rw [Bond.comp_G, Bond.comp_F]
  change Q.rel.F (K.G (e.rel.d (K.F (Q.rel.G t)))) = Q.rel.F (Q.rel.G t)
  rw [epic_target_closure e he]
  change Q.rel.F (K.G (K.F (K.G (K.F (Q.rel.G t))))) = Q.rel.F (Q.rel.G t)
  rw [K.GFG]
  exact congrArg Q.rel.F (Q.col_closed t)

/-- Every image object is fixed by the restricted context's object closure. -/
theorem column_F_val (R : Bond I J) (b : Image R) :
    (column R (J.F b.val)).val = b.val := by
  apply rel_antisymm
  · have h := J.G_antitone (R.rel.le_d (J.F b.val))
    change (column R (J.F b.val)).val ⊑ J.c b.val at h
    rw [image_closed R b] at h
    exact h
  · have h := (imageContext R).le_c b
    change b.val ⊑ ((imageContext R).G ((imageContext R).F b)).val at h
    rw [imageContext_F, imageContext_G] at h
    exact h

/-- Equal target closures give the same literal image subset of the target carrier. -/
noncomputable def imageMap (R : Bond I J) (Q : Bond K J)
    (hd : ∀ t, R.rel.d t = Q.rel.d t) (b : Image R) : Image Q := by
  refine ⟨b.val, ?_⟩
  obtain ⟨a, ha⟩ := (column Q (J.F b.val)).property
  refine ⟨a, ha.trans ?_⟩
  have h := congrArg J.G (hd (J.F b.val))
  change (column R (J.F b.val)).val = (column Q (J.F b.val)).val at h
  exact h.symm.trans (column_F_val R b)

/-- Equality of the image subsets, retaining their distinct source extent witnesses. -/
theorem same_image (R : Bond I J) (Q : Bond K J)
    (hd : ∀ t, R.rel.d t = Q.rel.d t) (b : Y) :
    (∃ a : I.Extent, (bondLeft R a).val = b) ↔
      (∃ a : K.Extent, (bondLeft Q a).val = b) :=
  ⟨fun h ↦ (imageMap R Q hd ⟨b, h⟩).property,
    fun h ↦ (imageMap Q R (fun t ↦ (hd t).symm) ⟨b, h⟩).property⟩

/-- The comparison incidence has identical rows on the two equal image subsets. -/
noncomputable def comparison (R : Bond I J) (Q : Bond K J)
    (hd : ∀ t, R.rel.d t = Q.rel.d t) : Bond (imageContext R) (imageContext Q) :=
  inclusionBond (imageContext Q) (imageContext R) (imageMap R Q hd)
    (fun b t ↦ (imageContext_incidence R b t).trans
      (imageContext_incidence Q (imageMap R Q hd b) t).symm)

theorem comparison_monic (R : Bond I J) (Q : Bond K J)
    (hd : ∀ t, R.rel.d t = Q.rel.d t) :
    @Mono LatticeContext.{u} _ (ofContext (imageContext R)) (ofContext (imageContext Q))
      (comparison R Q hd) :=
  inclusion_mono (imageContext Q) (imageContext R) (imageMap R Q hd)
    (fun b t ↦ (imageContext_incidence R b t).trans
      (imageContext_incidence Q (imageMap R Q hd b) t).symm)

theorem comparison_epic (R : Bond I J) (Q : Bond K J)
    (hd : ∀ t, R.rel.d t = Q.rel.d t) :
    @Epi LatticeContext.{u} _ (ofContext (imageContext R)) (ofContext (imageContext Q))
      (comparison R Q hd) := by
  apply (epic_iff_target_closure (comparison R Q hd)).mpr
  intro t
  exact (factor_target_closure R t).symm.trans ((hd t).trans (factor_target_closure Q t))

noncomputable def comparisonIso (R : Bond I J) (Q : Bond K J)
    (hd : ∀ t, R.rel.d t = Q.rel.d t) :
    ofContext (imageContext R) ≅ ofContext (imageContext Q) := by
  let hi := isIso_of_monic_epic (comparison R Q hd)
    (comparison_monic R Q hd) (comparison_epic R Q hd)
  exact @asIso LatticeContext.{u} _ (ofContext (imageContext R))
    (ofContext (imageContext Q)) (comparison R Q hd) hi

noncomputable def factorIso (Q : Bond K J)
    (hm : @Mono LatticeContext.{u} _ (ofContext K) (ofContext J) Q) :
    ofContext K ≅ ofContext (imageContext Q) := by
  let hi := factor_isIso_of_monic Q hm
  exact @asIso LatticeContext.{u} _ (ofContext K)
    (ofContext (imageContext Q)) (factor Q) hi

theorem comparison_inclusion (R : Bond I J) (Q : Bond K J)
    (hd : ∀ t, R.rel.d t = Q.rel.d t) :
    Bond.comp (inclusion Q) (comparison R Q hd) = inclusion R := by
  apply Bond.ext
  intro b t
  exact inclusion_postcompose J (imageContext Q) Subtype.val
    (imageContext_incidence Q) (comparison R Q hd) b t

theorem comparison_factor (R : Bond I J) (e : Bond I K) (Q : Bond K J)
    (hc : Bond.comp Q e = R) (hd : ∀ t, R.rel.d t = Q.rel.d t) :
    Bond.comp (comparison R Q hd) (factor R) = Bond.comp (factor Q) e := by
  apply Bond.ext
  intro a t
  have h := inclusion_postcompose (imageContext Q) (imageContext R) (imageMap R Q hd)
    (fun b t ↦ (imageContext_incidence R b t).trans
      (imageContext_incidence Q (imageMap R Q hd b) t).symm) (factor R) a t
  exact h.trans ((congrArg (fun P ↦ P.rel.incidence a t) hc).to_iff.symm)

/-- The comparison is a unique actual category isomorphism satisfying both triangles. -/
theorem factorization_unique (R : Bond I J) (e : Bond I K) (Q : Bond K J)
    (he : @Epi LatticeContext.{u} _ (ofContext I) (ofContext K) e)
    (hm : @Mono LatticeContext.{u} _ (ofContext K) (ofContext J) Q)
    (hc : Bond.comp Q e = R) :
    ∃! S : @Iso LatticeContext.{u} _ (ofContext (imageContext R)) (ofContext K),
      Bond.comp (S.hom : Bond (imageContext R) K) (factor R) = e ∧
        Bond.comp Q (S.hom : Bond (imageContext R) K) = inclusion R := by
  have hd (t : V) : R.rel.d t = Q.rel.d t :=
    (congrArg (fun P ↦ P.rel.d t) hc).symm.trans (composite_target_closure e Q he t)
  let C := comparisonIso R Q hd
  let P := factorIso Q hm
  let S := C ≪≫ P.symm
  let Pi : Bond (imageContext Q) K := P.inv
  have hpi : Bond.comp Pi (factor Q) = Bond.id K := P.hom_inv_id
  have hip : Bond.comp (factor Q) Pi = Bond.id (imageContext Q) := P.inv_hom_id
  have hqp : Bond.comp Q Pi = inclusion Q := by
    calc
      Bond.comp Q Pi = Bond.comp (Bond.comp (inclusion Q) (factor Q)) Pi := by
        rw [factorization Q]
      _ = Bond.comp (inclusion Q) (Bond.comp (factor Q) Pi) :=
        (Bond.assoc Pi (factor Q) (inclusion Q)).symm
      _ = inclusion Q := by rw [hip, Bond.comp_id]
  have hs₁ : Bond.comp (S.hom : Bond (imageContext R) K) (factor R) = e := by
    change Bond.comp (Bond.comp Pi (comparison R Q hd)) (factor R) = e
    rw [← Bond.assoc, comparison_factor R e Q hc hd, Bond.assoc, hpi, Bond.id_comp]
  have hs₂ : Bond.comp Q (S.hom : Bond (imageContext R) K) = inclusion R := by
    change Bond.comp Q (Bond.comp Pi (comparison R Q hd)) = inclusion R
    rw [Bond.assoc, hqp]
    exact comparison_inclusion R Q hd
  refine ⟨S, ⟨hs₁, hs₂⟩, ?_⟩
  intro T ht
  apply Iso.ext
  exact (factor_epic R).left_cancellation T.hom S.hom (ht.1.trans hs₁.symm)

end BondChecks.UniquenessChecks
