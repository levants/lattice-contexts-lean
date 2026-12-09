module

public import BondChecksMonics
public import Mathlib.CategoryTheory.Balanced

/-!
# Epic kernels, closure identities, and explicit inverses of bimorphisms

This follows the new manuscript arguments: transpose epic cancellation, derive
the two closure identities from the kernel conditions, construct the inverse
incidence, prove that it is a bond, and check both inverse equations directly.
The final statements are Mathlib `IsIso` and `Balanced` in the bond category.
-/

@[expose] public section

universe u

namespace BondChecks.BalancedChecks
open CharacterizationsChecks Lean.Order Lean.Order.PartialOrder
open CategoryTheory BondChecks.Categorical BondChecks.Monics

variable {X U Y V : Type u}
variable [Lean.Order.CompleteLattice X] [Lean.Order.CompleteLattice U]
variable [Lean.Order.CompleteLattice Y] [Lean.Order.CompleteLattice V]
variable {I : Context X U} {J : Context Y V}

/-- Transposing turns epic cancellation into monic cancellation, for every source. -/
theorem transpose_mono_of_epi (R : Bond I J)
    (he : @Epi LatticeContext.{u} _ (ofContext I) (ofContext J) R) :
    @Mono LatticeContext.{u} _ (ofContext J.transpose) (ofContext I.transpose)
      R.transpose where
  right_cancellation {Z} Q₁ Q₂ h := by
    let P₁ : Bond Z.context J.transpose := Q₁
    let P₂ : Bond Z.context J.transpose := Q₂
    have ht : (Bond.comp R.transpose P₁).transpose = (Bond.comp R.transpose P₂).transpose :=
      congrArg Bond.transpose h
    have hc := (Bond.transpose_comp R.transpose P₁).symm.trans
      (ht.trans (Bond.transpose_comp R.transpose P₂))
    have hq := he.left_cancellation (Z := ofContext Z.context.transpose)
      P₁.transpose P₂.transpose hc
    exact congrArg Bond.transpose hq

/-- The epic kernel comparison is on the target attribute carrier, not its objects. -/
theorem epic_kernel_necessity (R : Bond I J)
    (he : @Epi LatticeContext.{u} _ (ofContext I) (ofContext J) R) :
    SameKernel R.rel.G J.G :=
  monic_kernel_necessity R.transpose (transpose_mono_of_epi R he)

/-- A monic bond induces exactly the source object closure. -/
theorem monic_source_closure (R : Bond I J)
    (hm : @Mono LatticeContext.{u} _ (ofContext I) (ofContext J) R) (a : X) :
    R.rel.c a = I.c a := by
  have hf := (monic_kernel_necessity R hm (R.rel.c a) a).mp (R.rel.FGF a)
  calc
    R.rel.c a = I.c (R.rel.c a) := (R.col_closed (R.rel.F a)).symm
    _ = I.c a := congrArg I.G hf

/-- An epic bond induces exactly the target attribute closure. -/
theorem epic_target_closure (R : Bond I J)
    (he : @Epi LatticeContext.{u} _ (ofContext I) (ofContext J) R) (t : V) :
    R.rel.d t = J.d t := by
  have hg := (epic_kernel_necessity R he (R.rel.d t) t).mp (R.rel.GFG t)
  calc
    R.rel.d t = J.d (R.rel.d t) := (R.row_closed (R.rel.G t)).symm
    _ = J.d t := congrArg J.F hg

/-- The reverse transpose cancellation implication, needed for epic sufficiency. -/
theorem epi_of_transpose_mono (R : Bond I J)
    (hm : @Mono LatticeContext.{u} _ (ofContext J.transpose) (ofContext I.transpose)
      R.transpose) : @Epi LatticeContext.{u} _ (ofContext I) (ofContext J) R where
  left_cancellation {Z} Q₁ Q₂ h := by
    let P₁ : Bond J Z.context := Q₁
    let P₂ : Bond J Z.context := Q₂
    have ht : (Bond.comp P₁ R).transpose = (Bond.comp P₂ R).transpose :=
      congrArg Bond.transpose h
    have hc := (Bond.transpose_comp P₁ R).symm.trans
      (ht.trans (Bond.transpose_comp P₂ R))
    have hq := hm.right_cancellation (Z := ofContext Z.context.transpose)
      P₁.transpose P₂.transpose hc
    exact congrArg Bond.transpose hq

/-- Both directions of the epic kernel test, obtained from the monic test by transpose. -/
theorem epic_iff_same_kernel (R : Bond I J) :
    @Epi LatticeContext.{u} _ (ofContext I) (ofContext J) R ↔
      SameKernel R.rel.G J.G :=
  ⟨epic_kernel_necessity R,
    fun h ↦ epi_of_transpose_mono R (monic_kernel_sufficiency R.transpose h)⟩

/-- Equality of source closures implies the row-kernel equality, by the Galois identities. -/
theorem source_kernel_of_closure (R : Bond I J) (h : ∀ a, R.rel.c a = I.c a) :
    SameKernel R.rel.F I.F := by
  intro a b
  constructor
  · intro hf
    have hc := congrArg R.rel.G hf
    change R.rel.c a = R.rel.c b at hc
    rw [h a, h b] at hc
    have he := congrArg I.F hc
    change I.F (I.G (I.F a)) = I.F (I.G (I.F b)) at he
    rw [I.FGF, I.FGF] at he
    exact he
  · exact source_generator_eq R

theorem monic_iff_source_closure (R : Bond I J) :
    @Mono LatticeContext.{u} _ (ofContext I) (ofContext J) R ↔
      ∀ a, R.rel.c a = I.c a :=
  ⟨monic_source_closure R,
    fun h ↦ monic_kernel_sufficiency R (source_kernel_of_closure R h)⟩

/-- Equality of target closures implies the column-kernel equality, with correct carriers. -/
theorem target_kernel_of_closure (R : Bond I J) (h : ∀ t, R.rel.d t = J.d t) :
    SameKernel R.rel.G J.G := by
  intro t s
  constructor
  · intro hg
    have hd := congrArg R.rel.F hg
    change R.rel.d t = R.rel.d s at hd
    rw [h t, h s] at hd
    have he := congrArg J.G hd
    change J.G (J.F (J.G t)) = J.G (J.F (J.G s)) at he
    rw [J.GFG, J.GFG] at he
    exact he
  · exact source_generator_eq R.transpose

theorem epic_iff_target_closure (R : Bond I J) :
    @Epi LatticeContext.{u} _ (ofContext I) (ofContext J) R ↔
      ∀ t, R.rel.d t = J.d t :=
  ⟨epic_target_closure R,
    fun h ↦ (epic_iff_same_kernel R).mpr (target_kernel_of_closure R h)⟩

/-- The inverse's row generator, with all carriers retained. -/
noncomputable def inverseF (R : Bond I J) (b : Y) : U := I.F (R.rel.G (J.F b))

/-- The inverse's column generator. -/
noncomputable def inverseG (R : Bond I J) (t : U) : Y := J.G (R.rel.F (I.G t))

/-- The two antitone inequalities in the author's inverse-incidence lemma. -/
theorem inverse_middle_iff (R : Bond I J)
    (hm : @Mono LatticeContext.{u} _ (ofContext I) (ofContext J) R)
    (he : @Epi LatticeContext.{u} _ (ofContext I) (ofContext J) R) (b : Y) (t : U) :
    R.rel.F (I.G t) ⊑ J.F b ↔ R.rel.G (J.F b) ⊑ I.G t := by
  constructor
  · intro h
    have hg := R.rel.G_antitone h
    change R.rel.G (J.F b) ⊑ R.rel.c (I.G t) at hg
    rw [monic_source_closure R hm, Context.c, I.GFG] at hg
    exact hg
  · intro h
    have hf := R.rel.F_antitone h
    change R.rel.F (I.G t) ⊑ R.rel.d (J.F b) at hf
    rw [epic_target_closure R he, Context.d, J.FGF] at hf
    exact hf

/-- The two incidence descriptions of the proposed inverse relation. -/
theorem inverse_incidence_iff (R : Bond I J)
    (hm : @Mono LatticeContext.{u} _ (ofContext I) (ofContext J) R)
    (he : @Epi LatticeContext.{u} _ (ofContext I) (ofContext J) R) (b : Y) (t : U) :
    J.incidence b (R.rel.F (I.G t)) ↔ I.incidence (R.rel.G (J.F b)) t := by
  rw [J.incidence_iff_le_F, I.incidence_iff_le_G]
  exact inverse_middle_iff R hm he b t

/-- The four equivalences in the expanded five-condition incidence chain. -/
theorem inverse_incidence_chain (R : Bond I J)
    (hm : @Mono LatticeContext.{u} _ (ofContext I) (ofContext J) R)
    (he : @Epi LatticeContext.{u} _ (ofContext I) (ofContext J) R) (b : Y) (t : U) :
    (J.incidence b (R.rel.F (I.G t)) ↔ R.rel.F (I.G t) ⊑ J.F b) ∧
    (R.rel.F (I.G t) ⊑ J.F b ↔ b ⊑ J.G (R.rel.F (I.G t))) ∧
    (b ⊑ J.G (R.rel.F (I.G t)) ↔ I.incidence (R.rel.G (J.F b)) t) ∧
    (I.incidence (R.rel.G (J.F b)) t ↔ t ⊑ I.F (R.rel.G (J.F b))) :=
  ⟨J.incidence_iff_le_F _ _,
    (J.incidence_iff_le_F _ _).symm.trans (J.incidence_iff_le_G _ _),
    (J.incidence_iff_le_G _ _).symm.trans (inverse_incidence_iff R hm he b t),
    I.incidence_iff_le_F _ _⟩

/-- The inverse relation's antitone Galois law is derived from that equivalence. -/
theorem inverse_galois (R : Bond I J)
    (hm : @Mono LatticeContext.{u} _ (ofContext I) (ofContext J) R)
    (he : @Epi LatticeContext.{u} _ (ofContext I) (ofContext J) R) (b : Y) (t : U) :
    t ⊑ inverseF R b ↔ b ⊑ inverseG R t := by
  exact (I.incidence_iff_le_F _ _).symm.trans
    ((inverse_incidence_iff R hm he b t).symm.trans (J.incidence_iff_le_G _ _))

/-- The inverse is a bond: the Galois law supplies every context axiom, and the
generators are closed because they lie in the ranges of `I.F` and `J.G`. -/
noncomputable def inverseBond (R : Bond I J)
    (hm : @Mono LatticeContext.{u} _ (ofContext I) (ofContext J) R)
    (he : @Epi LatticeContext.{u} _ (ofContext I) (ofContext J) R) : Bond J I :=
  Bond.ofGalois (inverseF R) (inverseG R) (inverse_galois R hm he)
    (fun b ↦ I.FGF (R.rel.G (J.F b))) (fun t ↦ J.GFG (R.rel.F (I.G t)))

/-- The constructed bond is literally the relation displayed in the manuscript. -/
theorem inverseBond_incidence (R : Bond I J)
    (hm : @Mono LatticeContext.{u} _ (ofContext I) (ofContext J) R)
    (he : @Epi LatticeContext.{u} _ (ofContext I) (ofContext J) R) (b : Y) (t : U) :
    (inverseBond R hm he).rel.incidence b t ↔ J.incidence b (R.rel.F (I.G t)) :=
  (J.incidence_iff_le_G _ _).symm

theorem inverseBond_F (R : Bond I J)
    (hm : @Mono LatticeContext.{u} _ (ofContext I) (ofContext J) R)
    (he : @Epi LatticeContext.{u} _ (ofContext I) (ofContext J) R) (b : Y) :
    (inverseBond R hm he).rel.F b = I.F (R.rel.G (J.F b)) := Bond.ofGalois_F ..

theorem inverseBond_G (R : Bond I J)
    (hm : @Mono LatticeContext.{u} _ (ofContext I) (ofContext J) R)
    (he : @Epi LatticeContext.{u} _ (ofContext I) (ofContext J) R) (t : U) :
    (inverseBond R hm he).rel.G t = J.G (R.rel.F (I.G t)) := Bond.ofGalois_G ..

/-- The extracted corollary: a bond with exactly the specified incidence and generators. -/
theorem inverse_incidence_bond (R : Bond I J)
    (hm : @Mono LatticeContext.{u} _ (ofContext I) (ofContext J) R)
    (he : @Epi LatticeContext.{u} _ (ofContext I) (ofContext J) R) :
    ∃ S : Bond J I,
      (∀ b t, S.rel.incidence b t ↔ J.incidence b (R.rel.F (I.G t))) ∧
      (∀ b, S.rel.F b = I.F (R.rel.G (J.F b))) ∧
      (∀ t, S.rel.G t = J.G (R.rel.F (I.G t))) :=
  ⟨inverseBond R hm he, inverseBond_incidence R hm he,
    inverseBond_F R hm he, inverseBond_G R hm he⟩

/-- Pointwise verification of the target-side inverse equation. -/
theorem comp_inverse_incidence (R : Bond I J)
    (hm : @Mono LatticeContext.{u} _ (ofContext I) (ofContext J) R)
    (he : @Epi LatticeContext.{u} _ (ofContext I) (ofContext J) R) (b : Y) (t : V) :
    (Bond.comp R (inverseBond R hm he)).rel.incidence b t ↔ J.incidence b t := by
  rw [Bond.comp_incidence, inverseBond_F]
  change R.rel.incidence (I.c (R.rel.G (J.F b))) t ↔ J.incidence b t
  rw [R.col_closed, R.rel.incidence_iff_le_F]
  change t ⊑ R.rel.d (J.F b) ↔ J.incidence b t
  rw [epic_target_closure R he, Context.d, J.FGF, J.incidence_iff_le_F]

/-- Pointwise verification of the source-side inverse equation. -/
theorem inverse_comp_incidence (R : Bond I J)
    (hm : @Mono LatticeContext.{u} _ (ofContext I) (ofContext J) R)
    (he : @Epi LatticeContext.{u} _ (ofContext I) (ofContext J) R) (a : X) (t : U) :
    (Bond.comp (inverseBond R hm he) R).rel.incidence a t ↔ I.incidence a t := by
  rw [Bond.comp_incidence, inverseBond_incidence]
  rw [inverse_incidence_iff R hm he]
  change I.incidence (R.rel.G (J.d (R.rel.F a))) t ↔ I.incidence a t
  rw [R.row_closed]
  change I.incidence (R.rel.c a) t ↔ I.incidence a t
  rw [monic_source_closure R hm]
  exact I.close_left a t

theorem comp_inverse (R : Bond I J)
    (hm : @Mono LatticeContext.{u} _ (ofContext I) (ofContext J) R)
    (he : @Epi LatticeContext.{u} _ (ofContext I) (ofContext J) R) :
    Bond.comp R (inverseBond R hm he) = Bond.id J :=
  Bond.ext (comp_inverse_incidence R hm he)

theorem inverse_comp (R : Bond I J)
    (hm : @Mono LatticeContext.{u} _ (ofContext I) (ofContext J) R)
    (he : @Epi LatticeContext.{u} _ (ofContext I) (ofContext J) R) :
    Bond.comp (inverseBond R hm he) R = Bond.id I :=
  Bond.ext (inverse_comp_incidence R hm he)

/-- The explicit inverse equations supply the actual Mathlib isomorphism predicate. -/
theorem isIso_of_monic_epic (R : Bond I J)
    (hm : @Mono LatticeContext.{u} _ (ofContext I) (ofContext J) R)
    (he : @Epi LatticeContext.{u} _ (ofContext I) (ofContext J) R) :
    @IsIso LatticeContext.{u} _ (ofContext I) (ofContext J) R :=
  ⟨⟨inverseBond R hm he, inverse_comp R hm he, comp_inverse R hm he⟩⟩

/-- Isomorphisms are exactly the bonds satisfying both pointwise kernel comparisons. -/
theorem isIso_iff_kernels (R : Bond I J) :
    @IsIso LatticeContext.{u} _ (ofContext I) (ofContext J) R ↔
      SameKernel R.rel.F I.F ∧ SameKernel R.rel.G J.G := by
  constructor
  · intro hi
    have hm := @IsIso.mono_of_iso LatticeContext.{u} _ (ofContext J) (ofContext I) R hi
    have he := @IsIso.epi_of_iso LatticeContext.{u} _ (ofContext I) (ofContext J) R hi
    exact ⟨monic_kernel_necessity R hm, epic_kernel_necessity R he⟩
  · intro ⟨hf, hg⟩
    exact isIso_of_monic_epic R (monic_kernel_sufficiency R hf)
      ((epic_iff_same_kernel R).mpr hg)

/-- Isomorphisms are equivalently characterized by both source/target closure identities. -/
theorem isIso_iff_closures (R : Bond I J) :
    @IsIso LatticeContext.{u} _ (ofContext I) (ofContext J) R ↔
      (∀ a, R.rel.c a = I.c a) ∧ (∀ t, R.rel.d t = J.d t) := by
  constructor
  · intro hi
    have hm := @IsIso.mono_of_iso LatticeContext.{u} _ (ofContext J) (ofContext I) R hi
    have he := @IsIso.epi_of_iso LatticeContext.{u} _ (ofContext I) (ofContext J) R hi
    exact ⟨monic_source_closure R hm, epic_target_closure R he⟩
  · intro ⟨hc, hd⟩
    exact isIso_of_monic_epic R ((monic_iff_source_closure R).mpr hc)
      ((epic_iff_target_closure R).mpr hd)

/-- Balancedness of the entire existing category, with no appeal to Sup equivalence. -/
instance bondCategoryBalanced : Balanced LatticeContext.{u} where
  isIso_of_mono_of_epi R hm he := isIso_of_monic_epic R hm he

end BondChecks.BalancedChecks
