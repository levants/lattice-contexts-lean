module
public import LimitsChecks.BondPreservation

/-! # A Boolean obstruction and equalizers in the full row-separated subcategory -/
@[expose] public section
noncomputable section
universe u
namespace LimitsChecks.Boundary
open CharacterizationsChecks BondChecks BondChecks.Categorical CategoryTheory
open Lean.Order Lean.Order.PartialOrder
open scoped Std.Internal.Order

variable {K L : FunctionalContext.{u}}
open CategoryTheory.Limits UnrestrictedEqualizers

/-- Two generators, lifted to the universe of the target. -/
abbrev Two := ULift.{u} Bool

/-- Change only the value at the top of the Boolean square. -/
def alter (y z : L.original.objects) (e : L.original.context.F y = L.original.context.F z) :
    free Two ⟶ L := by
  classical
  let a := extend (K := L) (fun _ : Two ↦ y)
  refine ⟨fun B ↦ if ∀ i, B i then z else a.obj B, a.attr, ?_⟩
  intro B v
  rw [a.law]
  dsimp only
  split
  · rename_i full
    have hy : a.obj B = y := by
      refine rel_antisymm (sup_le _ ?_) (le_sup _ ⟨⟨true⟩, full _, rfl⟩)
      rintro _ ⟨i, _, rfl⟩
      exact rel_refl
    rw [hy, L.original.context.incidence_iff_le_F, e, L.original.context.incidence_iff_le_F]
  · exact Iff.rfl

/-- Precisely the proper subsets equalize the Boolean pair. -/
theorem proper (y z : L.original.objects) (e : L.original.context.F y = L.original.context.F z)
    (ne : y ≠ z) (B : Two.{u} → Prop) :
    (extend (K := L) (fun _ : Two ↦ y)).obj B = (alter (L := L) y z e).obj B ↔
      ¬ ∀ i, B i := by
  classical
  unfold alter
  dsimp only
  split
  · rename_i full
    have hy : Sup (image (fun _ : Two ↦ y) B) = y := by
      refine rel_antisymm (sup_le _ ?_) (le_sup _ ⟨⟨true⟩, full _, rfl⟩)
      rintro _ ⟨i, _, rfl⟩
      exact rel_refl
    change Sup (image (fun _ : Two ↦ y) B) = z ↔ _
    rw [hy]
    exact ⟨fun h ↦ (ne h).elim, fun hf ↦ (hf full).elim⟩
  · exact ⟨fun _ ↦ by assumption, fun _ ↦ rfl⟩

/-- The two atoms would lift, and the join of their lifts would map to the missing top. -/
theorem obstruction (y z : L.original.objects)
    (e : L.original.context.F y = L.original.context.F z) (ne : y ≠ z) :
    ¬ HasEqualizer (extend (K := L) (fun _ : Two ↦ y)) (alter (L := L) y z e) := by
  intro he
  let a := extend (K := L) (fun _ : Two ↦ y)
  let b := alter (L := L) y z e
  obtain ⟨_, range⟩ := object_image a b (limit.isLimit (parallelPair a b))
  let m := (limit.cone (parallelPair a b)).π.app WalkingParallelPair.zero
  have r : Set.range m.obj = {x | a.obj x = b.obj x} := range
  let S := fun x : Two.{u} → Prop ↦ ¬ ∀ i, x i
  have hit : Sup S ∈ Set.range m.obj := by
    apply freeRange
    intro x hx
    rw [r]
    exact (proper (L := L) y z e ne x).mpr hx
  rw [r] at hit
  apply (proper (L := L) y z e ne (Sup S)).mp hit
  intro i
  apply (sup_predicate S i).mpr
  refine ⟨fun j ↦ j = i, ?_, rfl⟩
  intro h
  have bad : (⟨true⟩ : Two) = ⟨false⟩ := (h ⟨true⟩).trans (h ⟨false⟩).symm
  cases bad

/-- Existence in the unrestricted category for every pair with a specified codomain. -/
def ExistsAt (L : FunctionalContext.{u}) : Prop :=
  ∀ (X : FunctionalContext.{u}) (f h : X ⟶ L), HasEqualizer f h

/-- Existence at a fixed target characterizes separation. -/
theorem existsIff (L : FunctionalContext.{u}) :
    ExistsAt L ↔ Function.Injective L.original.context.F := by
  refine ⟨?_, fun inj _ f h ↦ hasEqualizerOfInjective f h inj⟩
  intro all y z e
  by_contra ne
  exact obstruction (L := L) y z e ne (all _ _ _)

/-- The same condition forces all incoming object components to preserve joins. -/
theorem joinsIff (L : FunctionalContext.{u}) :
    (∀ (X : FunctionalContext.{u}) (f : X ⟶ L), PreservesJoins f.obj) ↔
      Function.Injective L.original.context.F := by
  refine ⟨?_, fun inj _ f ↦ forced f inj⟩
  intro all
  apply (existsIff L).mp
  intro X f h
  have hc : ClosedUnderJoins f h := (objectCarrier (all X f) (all X h)).joins
  exact ⟨⟨fork f h hc, isLimit f h hc⟩⟩

/-- For separated endpoints the ambient limiting fork already has separated vertex.
Fullness makes its lifts and uniqueness internal without changing either component. -/
theorem fullSubcategory (ik : Function.Injective K.original.context.F)
    (il : Function.Injective L.original.context.F) (f h : K ⟶ L) :
    ∃ s : Fork f h, Function.Injective s.pt.original.context.F ∧ Nonempty (IsLimit s) := by
  let hc := closedOfInjective f h il
  let E := equalizerObject f h hc
  let m := UnrestrictedEqualizers.inclusion f h hc
  refine ⟨fork f h hc, ?_, ⟨isLimit f h hc⟩⟩
  change Function.Injective E.original.context.F
  intro x y e
  apply Subtype.ext
  apply ik
  apply sup_congr
  intro t
  change K.original.context.incidence (m.obj x) t ↔ K.original.context.incidence (m.obj y) t
  rw [← m.law, ← m.law, E.original.context.incidence_iff_le_F, e,
    E.original.context.incidence_iff_le_F]

/-- Closing the ambient join recovers the value of a normalized component. -/
theorem normalizedJoin (f : K ⟶ L) (closed : ∀ x, L.original.context.c (f.obj x) = f.obj x)
    (S : K.original.objects → Prop) :
    f.obj (Sup S) = L.original.context.c (Sup (image f.obj S)) :=
  (closed _).symm.trans (congrArg L.original.context.G (sameRow f S))

/-- A range is closed under joins of arbitrary subsets precisely when it contains
the suprema of images of predicates, with the empty predicate allowed. -/
theorem rangeSubsets (f : K ⟶ L) :
    (∀ S, Sup (image f.obj S) ∈ Set.range f.obj) ↔
      ∀ P : L.original.objects → Prop, (∀ y, P y → y ∈ Set.range f.obj) →
        Sup P ∈ Set.range f.obj := by
  constructor
  · intro all P hp
    have e : Sup (image f.obj (fun x ↦ P (f.obj x))) = Sup P := by
      apply sup_congr
      intro y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hy
        obtain ⟨x, rfl⟩ := hp y hy
        exact ⟨x, hy, rfl⟩
    rw [← e]
    apply all
  · exact fun all S ↦ all _ (fun _ ⟨x, _, h⟩ ↦ ⟨x, h⟩)

/-- A concrete failure of raw product agreement. For the empty product, combining
gives bottom, but total incidence makes the canonical attribute top. -/
theorem emptyDifference :
    let I := total.original.context
    let J := fun _ : Empty ↦ I
    let R := fun _ : Empty ↦ Bond.id I
    let b := fun _ : Empty ↦ (True : Prop)
    (productBond I J R).representative.attr b ≠
      (combinedInfo I J (fun t ↦ (R t).representative)).attr b := by
  intro I J R b eq
  have hi : (True : Prop) ⊑ (productBond I J R).representative.attr b :=
    le_sup _ (show I.incidence _ True from trivial)
  have lo : (combinedInfo I J (fun t ↦ (R t).representative)).attr b ⊑ (False : Prop) :=
    iSup_le _ (fun i ↦ nomatch i)
  rw [eq] at hi
  exact lo (hi trivial)

end LimitsChecks.Boundary
end
