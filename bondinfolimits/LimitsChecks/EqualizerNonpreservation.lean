module

public import LimitsChecks.FunctionalCompleteness
public import LimitsChecks.EqualizerChain
public import LimitsChecks.ProductPreservation
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

/-! # Failure of equalizer preservation by the induced-bond functor -/

@[expose] public section
universe u
namespace LimitsChecks.Categorical
open CharacterizationsChecks BondChecks BondChecks.Categorical CategoryTheory CategoryTheory.Limits

/-- If every equalizing object is incident with a given attribute, every bond factoring through
the induced equalizer arrow has that attribute in each of its rows. Compare the identity bond. -/
theorem notPreservesEqualizerOfWitness {K L : JoinContext.{u}} (f h : K ⟶ L)
    (he : f.hom.induced = h.hom.induced)
    (witness : ∃ x t, ¬ K.original.context.incidence x t ∧
      ∀ z, f.hom.obj z = h.hom.obj z → K.original.context.incidence z t) :
    ¬ PreservesLimit (parallelPair f h) joinInducedBond := by
  intro hp
  have hl := isLimitForkMapOfIsLimit joinInducedBond (joinEqualizerFork f h).condition
    (joinEqualizerIsLimit f h)
  have hi : 𝟙 K.original ≫ joinInducedBond.map f = 𝟙 K.original ≫ joinInducedBond.map h :=
    congrArg (fun k : K.original ⟶ L.original ↦ 𝟙 K.original ≫ k) he
  obtain ⟨b, hb⟩ := Fork.IsLimit.lift' hl (𝟙 K.original) hi
  change Bond.comp (joinEqualizerι f h).hom.induced b = Bond.id K.original.context at hb
  obtain ⟨x, t, hxt, hz⟩ := witness
  apply hxt
  change (Bond.id K.original.context).rel.incidence x t
  rw [← hb]
  apply (Bond.comp_incidence (joinEqualizerι f h).hom.induced b x t).mpr
  apply (Info.induced_incidence (joinEqualizerι f h).hom _ t).mpr
  exact hz _ ((joinEqualizerContext f h).G (b.rel.F x)).property

/-- The equalizer of the two maps from the two-element chain to the three-element chain
is not preserved by the induced-bond functor. -/
theorem inducedBond_notPreservesChainEqualizer :
    ¬ PreservesLimit (parallelPair EqualizerChain.first EqualizerChain.second) joinInducedBond :=
  notPreservesEqualizerOfWitness _ _ EqualizerChain.induced_equal EqualizerChain.separation_witness

/-- Preservation of a transposed coequalizer would imply preservation of its equalizer. -/
theorem preservesEqualizerOfPreservesTransposeCoequalizer {K L : JoinContext.{u}} (f h : K ⟶ L)
    [PreservesColimit (parallelPair (joinTranspose.map f.op) (joinTranspose.map h.op))
      joinInducedBond] : PreservesLimit (parallelPair f h) joinInducedBond := by
  let e := joinEqualizerι f h
  have w := (joinEqualizerFork f h).condition
  let ft := joinTranspose.map f.op
  let ht := joinTranspose.map h.op
  have mapped := isColimitCoforkMapOfIsColimit joinInducedBond
    (joinCoequalizerCofork ft ht).condition (joinCoequalizerIsColimit ft ht)
  have commute {A B : JoinContext.{u}} (a : A ⟶ B) :
      joinInducedBond.map (joinTranspose.map a.op) =
      bondSelfDuality.functor.map (joinInducedBond.map a).op := induced_transpose a.hom
  have w' : joinInducedBond.map e ≫ joinInducedBond.map f =
      joinInducedBond.map e ≫ joinInducedBond.map h := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg joinInducedBond.map w
  have wo := congrArg (fun a : joinInducedBond.obj (joinEqualizerObject f h) ⟶
    joinInducedBond.obj L ↦ a.op) w'
  apply preservesLimit_of_preserves_limit_cone (joinEqualizerIsLimit f h)
  refine (isLimitMapConeForkEquiv joinInducedBond w).symm ?_
  refine (Fork.isLimitOfιEquivIsColimitOp _ _ w' wo rfl).symm ?_
  apply isColimitOfIsColimitCoforkMap bondSelfDuality.functor wo
  have transfer {A B Z : LatticeContext.{u}} {l r l' r' : A ⟶ B} {p p' : B ⟶ Z}
      {v : l ≫ p = r ≫ p} {v' : l' ≫ p' = r' ≫ p'}
      (hl : l = l') (hr : r = r') (hp : p = p') :
      IsColimit (Cofork.ofπ p v) → IsColimit (Cofork.ofπ p' v') := by
    cases hl
    cases hr
    cases hp
    exact id
  exact transfer (commute f) (commute h) (commute e) mapped

/-- Transposing the two chain maps gives a coequalizer that passage to bonds fails to preserve. -/
theorem inducedBond_notPreservesChainCoequalizer :
    ¬ PreservesColimit (parallelPair (joinTranspose.map EqualizerChain.first.op)
      (joinTranspose.map EqualizerChain.second.op)) joinInducedBond := by
  intro hp
  exact inducedBond_notPreservesChainEqualizer
    (preservesEqualizerOfPreservesTransposeCoequalizer _ _)

end LimitsChecks.Categorical
