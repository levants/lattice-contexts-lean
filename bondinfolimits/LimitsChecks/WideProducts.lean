module
public import LimitsChecks.FixedTarget

/-! # Products, coproducts and rigidity in the interval of wide subcategories
The predicates quantify over arbitrary candidate vertices, legs, and admitted mediators.
In particular the negative results do not assume a coordinate choice of product.
-/
@[expose] public section
noncomputable section
universe u
namespace LimitsChecks.Boundary
open CharacterizationsChecks BondChecks BondChecks.Categorical CategoryTheory
open Lean.Order Lean.Order.PartialOrder
open scoped Std.Internal.Order

variable {D : ClassOf.{u}} {T : Type u} {K L : FunctionalContext.{u}}

/-- Existence of an internal coproduct of a specified family, including the empty one. -/
def CoproductIn (D : ClassOf.{u}) (X : T → FunctionalContext.{u}) : Prop :=
  ∃ (P : FunctionalContext.{u}) (j : ∀ i, X i ⟶ P), (∀ i, D (j i)) ∧
    ∀ {Y : FunctionalContext.{u}} (a : ∀ i, X i ⟶ Y), (∀ i, D (a i)) →
      ∃! n : P ⟶ Y, D n ∧ ∀ i, j i ≫ n = a i

/-- Existence of an internal product of a specified family. -/
def ProductIn (D : ClassOf.{u}) (X : T → FunctionalContext.{u}) : Prop :=
  ∃ (P : FunctionalContext.{u}) (p : ∀ i, P ⟶ X i), (∀ i, D (p i)) ∧
    ∀ {Y : FunctionalContext.{u}} (a : ∀ i, Y ⟶ X i), (∀ i, D (a i)) →
      ∃! n : Y ⟶ P, D n ∧ ∀ i, n ≫ p i = a i

/-- Transpose a product and its unique mediators. -/
theorem dualProduct {X : T → FunctionalContext.{u}} (h : ProductIn D X) :
    CoproductIn (opposite D) (fun i ↦ flipObj (X i)) := by
  obtain ⟨P, p, dp, lifts⟩ := h
  refine ⟨flipObj P, fun i ↦ (p i).transpose, dp, ?_⟩
  intro Y a da
  obtain ⟨n, hn, un⟩ := @lifts (flipObj Y) (fun i ↦ (a i).transpose) da
  refine ⟨n.transpose, ⟨hn.1, fun i ↦ congrArg Info.transpose (hn.2 i)⟩, ?_⟩
  intro m hm
  exact congrArg Info.transpose (un m.transpose ⟨hm.1, fun i ↦ congrArg Info.transpose (hm.2 i)⟩)

/-- Only the contravariant components need preserve joins in a product cone. -/
theorem attrProduct (X : T → FunctionalContext.{u}) : ProductIn attrSide X := by
  let I := fun i ↦ (X i).original.context
  refine ⟨⟨ofContext (coordinate I)⟩, functionalProjection I,
    fun i ↦ insert_joins (X := fun s ↦ (X s).original.attributes) i, ?_⟩
  intro Y a da
  refine ⟨combinedInfo Y.original.context I a, ⟨combinedMap_joins (fun i ↦ (a i).attr) da,
    functional_factorization Y.original.context I a da⟩, ?_⟩
  exact fun m hm ↦ functional_unique _ I a m hm.1 hm.2

/-- Dually only the covariant components need preserve joins for coproducts. -/
theorem objCoproduct (X : T → FunctionalContext.{u}) : CoproductIn objSide X :=
  dualProduct (attrProduct (fun i ↦ flipObj (X i)))

/-- Coproducts of copies of the canonical two-element chain. -/
abbrev Powers (D : ClassOf.{u}) (T : Type u) :=
  CoproductIn D (fun _ : T ↦ free PUnit.{u+1})

/-- Any such coproduct forces agreement on the whole power set from the point tests. -/
theorem coproductTest (d : Intermediate D) (cop : Powers D T)
    (f h : free T ⟶ L) (df : D f) (dh : D h) (tests : ∀ i : T, point i ≫ f = point i ≫ h)
    (B : T → Prop) : f.obj B = h.obj B := by
  obtain ⟨P, j, dj, lifts⟩ := cop
  obtain ⟨m, ⟨dm, leg⟩, _⟩ := lifts point
    (fun i ↦ d.base _ (baseExtend (K := free T) (fun (_ : PUnit.{u+1}) j ↦ j = i)))
  have hit (i : T) : (fun j ↦ j = i) ∈ Set.range m.obj := by
    let z : PUnit.{u+1} → Prop := fun j ↦ j = PUnit.unit
    exact ⟨(j i).obj z, (congrArg (fun l : free PUnit.{u+1} ⟶ free T ↦ l.obj z) (leg i)).trans
      (extendOne (K := free T) (fun (_ : PUnit.{u+1}) j ↦ j = i) PUnit.unit)⟩
  obtain ⟨x, rfl⟩ := ontoFree m hit B
  have eq : m ≫ f = m ≫ h := by
    apply (lifts (fun i ↦ j i ≫ m ≫ f) (fun i ↦ d.comp _ _ (dj i) (d.comp _ _ dm df))).unique
    · exact ⟨d.comp _ _ dm df, fun i ↦ rfl⟩
    · refine ⟨d.comp _ _ dm dh, fun i ↦ ?_⟩
      rw [← Category.assoc, ← Category.assoc, leg, tests]
  exact congrArg (fun k : P ⟶ L ↦ k.obj x) eq

/-- An initial object forces agreement at the empty set by mapping into the free test. -/
theorem bottomTest (d : Intermediate D) (empty : Powers D PEmpty.{u+1})
    (f h : free T ⟶ L) (df : D f) (dh : D h) :
    f.obj (fun _ ↦ False) = h.obj (fun _ ↦ False) := by
  obtain ⟨P, j, _, lifts⟩ := empty
  obtain ⟨m, ⟨dm, _⟩, _⟩ := @lifts (free T) (fun i ↦ i.elim) (fun i ↦ i.elim)
  have eq : m ≫ f = m ≫ h :=
    (@lifts L (fun i ↦ i.elim) (fun i ↦ i.elim)).unique
      ⟨d.comp _ _ dm df, fun i ↦ i.elim⟩ ⟨d.comp _ _ dm dh, fun i ↦ i.elim⟩
  have e : m.obj bottom = (fun _ ↦ False) :=
    (preserves_bottom (f := m.obj) (forced m (separated T).1)).trans
      (funext fun i ↦ propext ((sup_predicate _ i).trans
        ⟨fun ⟨_, hf, _⟩ ↦ hf, False.elim⟩))
  rw [← e]
  exact congrArg (fun k : P ⟶ L ↦ k.obj bottom) eq

/-- The largest class with all coproducts is already forced by copowers of one context. -/
theorem greatestCoproduct (d : Intermediate D) (cop : ∀ T : Type u, Powers D T)
    (f : K ⟶ L) (df : D f) : objSide f := by
  apply joinsOfTests d _ f df
  intro Y T a b da db attr atoms
  exact coproductTest d (cop T) a b da db
    (pointTest a b attr atoms (bottomTest d (cop _) a b da db))

/-- The dual family of tests forces preservation by every attribute component. -/
theorem greatestProduct (d : Intermediate D)
    (prod : ∀ T : Type u, ProductIn D (fun _ : T ↦ flipObj (free PUnit.{u+1})))
    (f : K ⟶ L) (df : D f) : attrSide f :=
  greatestCoproduct (K := flipObj L) (L := flipObj K) (dualBase d)
    (fun T ↦ dualProduct (prod T)) f.transpose df

/-- All small products inside the given intermediate subcategory. -/
def ProductsIn (D : ClassOf.{u}) :=
  ∀ {T : Type u} (X : T → FunctionalContext.{u}), ProductIn D X

/-- All small coproducts inside the given intermediate subcategory. -/
def CoproductsIn (D : ClassOf.{u}) :=
  ∀ {T : Type u} (X : T → FunctionalContext.{u}), CoproductIn D X

/-- Products and equalizers together force the two-sided base. -/
theorem completeRigidity (d : Intermediate D) (p : ProductsIn D) (e : AllEq D)
    (f : K ⟶ L) : D f ↔ both f :=
  ⟨fun df ↦ ⟨greatest d e f df, greatestProduct d (fun _ ↦ p _) f df⟩, d.base f⟩

/-- Coproducts and coequalizers together force the same base. -/
theorem cocompleteRigidity (d : Intermediate D) (p : CoproductsIn D) (e : AllCoeq D)
    (f : K ⟶ L) : D f ↔ both f :=
  ⟨fun df ↦ ⟨greatestCoproduct d (fun _ ↦ p _) f df, greatestDual.2.2 D d e f df⟩, d.base f⟩

/-- No initial object in the attribute-only category, already on the empty copower test. -/
theorem noInitial : ¬ Powers attrSide.{0} PEmpty.{1} := by
  intro h
  let a : free PEmpty.{1} ⟶ total := extend (K := total) (fun _ ↦ False)
  let b : free PEmpty.{1} ⟶ total := ⟨fun _ ↦ True, a.attr, fun x v ↦ a.law x v⟩
  have da : attrSide a := forcedAttr a (separated _).2
  have db : attrSide b := forcedAttr b (separated _).2
  have e := bottomTest greatestDual.1 h a b da db
  have hf : a.obj (fun _ ↦ False) ⊑ False :=
    sup_le _ (fun _ ⟨_, he, _⟩ ↦ he.elim)
  rw [e] at hf
  exact hf trivial

/-- No binary coproduct of the two canonical chains, independently of the empty case. -/
theorem noBinary : ¬ Powers attrSide.{0} Two := by
  intro cop
  let a := extend (K := total) (fun _ : Two ↦ False)
  let b := alter (L := total) False True rfl
  have test (B : Two → Prop) : a.obj B = b.obj B ↔ ¬ ∀ i, B i :=
    proper (L := total) False True rfl (fun e ↦ Eq.mpr e trivial) B
  have atoms (i : Two) : a.obj (fun j ↦ j = i) = b.obj (fun j ↦ j = i) := by
    apply (test _).mpr
    intro all
    have ne : (⟨true⟩ : Two) = ⟨false⟩ := (all ⟨true⟩).trans (all ⟨false⟩).symm
    cases ne
  have eq := coproductTest greatestDual.1 cop a b (forcedAttr a (separated _).2)
    (forcedAttr b (separated _).2) (pointTest a b rfl atoms
      ((test _).mpr (fun all ↦ all ⟨true⟩))) (fun _ ↦ True)
  exact (test _).mp eq (fun _ ↦ trivial)

/-- The transposed chain has neither an empty nor a binary power on the object side. -/
theorem noPowers :
    (¬ ProductIn objSide (fun _ : PEmpty.{1} ↦ flipObj (free PUnit.{1}))) ∧
    (¬ ProductIn objSide (fun _ : Two.{0} ↦ flipObj (free PUnit.{1}))) :=
  ⟨fun h ↦ noInitial (dualProduct h), fun h ↦ noBinary (dualProduct h)⟩

open CategoryTheory.Limits

/-- Bundle the admitted maps as hom subtypes for the Mathlib completeness statements. -/
structure Wide (d : Intermediate D) where
  ctx : FunctionalContext.{u}

variable (d : Intermediate D)

/-- The category has the original objects, with only the chosen arrows. -/
instance wideCategory : Category (Wide d) where
  Hom X Y := {f : X.ctx ⟶ Y.ctx // D f}
  id X := ⟨𝟙 _, identities d X.ctx⟩
  comp a b := ⟨a.val ≫ b.val, d.comp _ _ a.property b.property⟩
  id_comp a := Subtype.ext (Category.id_comp a.val)
  comp_id a := Subtype.ext (Category.comp_id a.val)
  assoc a b c := Subtype.ext (Category.assoc a.val b.val c.val)

/-- Extract internal products, retaining the proof of admissibility of each lift. -/
theorem wideProducts [HasProducts.{u} (Wide d)] : ProductsIn D := by
  intro T X
  let F : T → Wide d := fun i ↦ ⟨X i⟩
  refine ⟨(∏ᶜ F).ctx, fun i ↦ (Pi.π F i).val, fun i ↦ (Pi.π F i).property, ?_⟩
  intro Y a da
  let b : ∀ i, (⟨Y⟩ : Wide d) ⟶ F i := fun i ↦ ⟨a i, da i⟩
  refine ⟨(Pi.lift b).val, ⟨(Pi.lift b).property,
    fun i ↦ congrArg Subtype.val (Pi.lift_comp_π b i)⟩, ?_⟩
  intro n hn
  let m : (⟨Y⟩ : Wide d) ⟶ ∏ᶜ F := ⟨n, hn.1⟩
  exact congrArg Subtype.val (Pi.hom_ext m (Pi.lift b) fun i ↦
    (Subtype.ext (hn.2 i) : m ≫ Pi.π F i = b i).trans (Pi.lift_comp_π b i).symm)

/-- Extract internal coproducts with the same restriction on mediators. -/
theorem wideCoproducts [HasCoproducts.{u} (Wide d)] : CoproductsIn D := by
  intro T X
  let F : T → Wide d := fun i ↦ ⟨X i⟩
  refine ⟨(∐ F).ctx, fun i ↦ (Sigma.ι F i).val, fun i ↦ (Sigma.ι F i).property, ?_⟩
  intro Y a da
  let b : ∀ i, F i ⟶ (⟨Y⟩ : Wide d) := fun i ↦ ⟨a i, da i⟩
  refine ⟨(Sigma.desc b).val, ⟨(Sigma.desc b).property,
    fun i ↦ congrArg Subtype.val (Sigma.ι_comp_desc b i)⟩, ?_⟩
  intro n hn
  let m : ∐ F ⟶ (⟨Y⟩ : Wide d) := ⟨n, hn.1⟩
  exact congrArg Subtype.val (Sigma.hom_ext m (Sigma.desc b) fun i ↦
    (Subtype.ext (hn.2 i) : Sigma.ι F i ≫ m = b i).trans (Sigma.ι_comp_desc b i).symm)

/-- Extract all internal equalizers. -/
theorem wideEqualizers [HasEqualizers (Wide d)] : AllEq D := by
  intro X Y f h df dh
  let a : (⟨X⟩ : Wide d) ⟶ ⟨Y⟩ := ⟨f, df⟩
  let b : (⟨X⟩ : Wide d) ⟶ ⟨Y⟩ := ⟨h, dh⟩
  refine ⟨(equalizer a b).ctx, (equalizer.ι a b).val, (equalizer.ι a b).property,
    congrArg Subtype.val (equalizer.condition a b), ?_⟩
  intro Z k dk eq
  let m : (⟨Z⟩ : Wide d) ⟶ ⟨X⟩ := ⟨k, dk⟩
  obtain ⟨n, hn, un⟩ := equalizer.existsUnique m (Subtype.ext eq : m ≫ a = m ≫ b)
  exact ⟨n.val, ⟨n.property, congrArg Subtype.val hn⟩,
    fun l hl ↦ congrArg Subtype.val (un ⟨l, hl.1⟩ (Subtype.ext hl.2))⟩

/-- Extract all internal coequalizers. -/
theorem wideCoequalizers [HasCoequalizers (Wide d)] : AllCoeq D := by
  intro X Y f h df dh
  let a : (⟨X⟩ : Wide d) ⟶ ⟨Y⟩ := ⟨f, df⟩
  let b : (⟨X⟩ : Wide d) ⟶ ⟨Y⟩ := ⟨h, dh⟩
  refine ⟨(coequalizer a b).ctx, (coequalizer.π a b).val, (coequalizer.π a b).property,
    congrArg Subtype.val (coequalizer.condition a b), ?_⟩
  intro Z k dk eq
  let m : (⟨Y⟩ : Wide d) ⟶ ⟨Z⟩ := ⟨k, dk⟩
  obtain ⟨n, hn, un⟩ := coequalizer.existsUnique m (Subtype.ext eq : a ≫ m = b ≫ m)
  exact ⟨n.val, ⟨n.property, congrArg Subtype.val hn⟩,
    fun l hl ↦ congrArg Subtype.val (un ⟨l, hl.1⟩ (Subtype.ext hl.2))⟩

/-- Among intermediate subcategories completeness alone determines the arrows. -/
theorem ofComplete [HasLimitsOfSize.{u, u} (Wide d)] (f : K ⟶ L) : D f ↔ both f :=
  completeRigidity d (wideProducts d) (wideEqualizers d) f

/-- Cocompleteness alone gives the same conclusion. -/
theorem ofCocomplete [HasColimitsOfSize.{u, u} (Wide d)] (f : K ⟶ L) : D f ↔ both f :=
  cocompleteRigidity d (wideCoproducts d) (wideCoequalizers d) f

end LimitsChecks.Boundary
end
