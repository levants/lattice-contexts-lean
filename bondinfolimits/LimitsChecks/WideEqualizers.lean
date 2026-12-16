module
public import LimitsChecks.RowSeparation

/-! # The greatest intermediate wide subcategory with equalizers
Wide subcategories use predicates on actual arrows. The internal universal
property quantifies only over admitted arrows and requires uniqueness there.
-/
@[expose] public section
noncomputable section
universe u
namespace LimitsChecks.Boundary
open CharacterizationsChecks BondChecks BondChecks.Categorical CategoryTheory
open Lean.Order Lean.Order.PartialOrder
open scoped Std.Internal.Order

variable {K L : FunctionalContext.{u}}

/-- A class of arrows of the unrestricted category. -/
abbrev ClassOf := ∀ ⦃X Y : FunctionalContext.{u}⦄, (X ⟶ Y) → Prop

/-- Object joins only. -/
def objSide : ClassOf.{u} := fun _ _ f ↦ PreservesJoins f.obj

/-- Attribute joins only. -/
def attrSide : ClassOf.{u} := fun _ _ f ↦ PreservesJoins f.attr

/-- Both components, the base of the interval. -/
def both : ClassOf.{u} := fun _ _ f ↦ objSide f ∧ attrSide f

/-- The base already contains every identity. -/
structure Intermediate (D : ClassOf.{u}) : Prop where
  base : ∀ {X Y} (f : X ⟶ Y), both f → D f
  comp : ∀ {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z), D f → D g → D (f ≫ g)

/-- In particular every intermediate class is wide. -/
theorem identities {D : ClassOf.{u}} (d : Intermediate D) (X : FunctionalContext.{u}) :
    D (𝟙 X) := d.base _ ⟨Revision.preservesJoins_id, Revision.preservesJoins_id⟩

/-- Covariant join preservation is stable under composition. -/
theorem intermediateObj : Intermediate objSide.{u} where
  base _ h := h.1
  comp f g hf hg :=
    Revision.preservesJoins_comp (f := f.obj) (g := g.obj) hf hg

/-- Every parallel pair of admitted arrows has an internal limiting fork. -/
def AllEq (D : ClassOf.{u}) : Prop :=
  ∀ {X Y : FunctionalContext.{u}} (f h : X ⟶ Y), D f → D h →
    ∃ (E : FunctionalContext.{u}) (m : E ⟶ X), D m ∧ m ≫ f = m ≫ h ∧
      ∀ {Z : FunctionalContext.{u}} (k : Z ⟶ X), D k → k ≫ f = k ≫ h →
        ∃! n : Z ⟶ E, D n ∧ n ≫ m = k

open UnrestrictedEqualizers in
/-- The set quotient suffices. The inherited object order makes the lift admissible. -/
theorem allObj : AllEq objSide.{u} := by
  intro X Y f h hf hh
  have hf' : PreservesJoins f.obj := hf
  have hh' : PreservesJoins h.obj := hh
  have hc : ClosedUnderJoins f h := (objectCarrier hf' hh').joins
  refine ⟨equalizerObject f h hc, UnrestrictedEqualizers.inclusion f h hc,
    objectInclusion_joins hf' hh',
    (fork f h hc).condition, ?_⟩
  intro Z k hk eq
  refine ⟨lift f h hc k eq, ⟨?_, factorization f h hc k eq⟩,
    fun n hn ↦ unique f h hc k eq n hn.2⟩
  exact objectFactor_joins hf' hh' (a := k.obj) hk
    (fun x ↦ congrArg (fun l : Z ⟶ Y ↦ l.obj x) eq)

/-- Each extension is in the two-sided base. -/
theorem baseExtend {T : Type u} (a : T → K.original.objects) :
    both (extend (K := K) a) :=
  ⟨extendJoins a, forcedAttr _ (separated T).2⟩

/-- The free extension takes the empty subset to bottom. -/
theorem extendEmpty {T : Type u} (a : T → K.original.objects) :
    (extend (K := K) a).obj (fun _ ↦ False) = Sup (fun _ ↦ False) :=
  sup_congr (fun _ ↦ ⟨fun ⟨_, h, _⟩ ↦ h, False.elim⟩)

/-- A map into a free test has an image closed under arbitrary joins. -/
theorem freeRange {T : Type u} (m : K ⟶ free T) (S : (T → Prop) → Prop)
    (hs : ∀ x, S x → x ∈ Set.range m.obj) : Sup S ∈ Set.range m.obj := by
  refine ⟨Sup (fun a ↦ S (m.obj a)), (forced m (separated T).1 _).trans ?_⟩
  apply sup_congr
  intro x
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro hx
    obtain ⟨a, rfl⟩ := hs x hx
    exact ⟨a, hx, rfl⟩

/-- The comparison arrow at a singleton. -/
def point {T : Type u} (i : T) : free PUnit.{u+1} ⟶ free T :=
  extend (K := free T) (fun _ j ↦ j = i)

/-- The two values of the comparison arrow test bottom and the given singleton. -/
theorem pointTest {T : Type u} (f h : free T ⟶ L)
    (attr : f.attr = h.attr) (atoms : ∀ i : T, f.obj (fun j ↦ j = i) = h.obj (fun j ↦ j = i))
    (bot : f.obj (fun _ ↦ False) = h.obj (fun _ ↦ False)) (i : T) :
    point i ≫ f = point i ≫ h := by
    let a : PUnit.{u+1} → (free T).original.objects := fun _ j ↦ j = i
    let k := extend (K := free T) a
    have he : k ≫ f = k ≫ h := by
      apply Info.ext
      · funext z
        change f.obj (k.obj z) = h.obj (k.obj z)
        by_cases hz : z PUnit.unit
        · have e : z = (fun j ↦ j = PUnit.unit) := by
            funext j
            cases j
            simp [hz]
          rw [e, show k.obj _ = _ from extendOne (K := free T) a PUnit.unit]
          exact atoms i
        · have e : z = (fun _ ↦ False) := by
            funext j
            cases j
            simp [hz]
          have empty : k.obj z = (fun _ ↦ False) := by
            rw [e]
            exact (extendEmpty (K := free T) a).trans (funext fun j ↦
              propext ((sup_predicate _ j).trans ⟨fun ⟨_, hf, _⟩ ↦ hf, False.elim⟩))
          rw [empty]
          exact bot
      · exact congrArg (fun r ↦ k.attr ∘ r) attr
    exact he

/-- An arrow into a power set hitting the singletons hits every subset. -/
theorem ontoFree {T : Type u} (m : K ⟶ free T)
    (hit : ∀ i : T, (fun j ↦ j = i) ∈ Set.range m.obj) (B : T → Prop) :
    B ∈ Set.range m.obj := by
  let S := fun x : T → Prop ↦ ∃ i, B i ∧ (fun j ↦ j = i) = x
  have union : Sup S = B := by
    funext j
    apply propext
    rw [sup_predicate]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact hi
    · exact fun hj ↦ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
  exact union ▸ freeRange m S (fun _ ⟨i, _, e⟩ ↦ e ▸ hit i)

/-- Agreement on the atoms forces agreement everywhere for an internal equalizer. -/
theorem freeTest {D : ClassOf.{u}} (d : Intermediate D) (all : AllEq D)
    {T : Type u} (f h : free T ⟶ L) (df : D f) (dh : D h)
    (attr : f.attr = h.attr) (atoms : ∀ i : T, f.obj (fun j ↦ j = i) = h.obj (fun j ↦ j = i))
    (B : T → Prop) : f.obj B = h.obj B := by
  obtain ⟨E, m, _, eq, lifts⟩ := all f h df dh
  have agree (x) (hx : x ∈ Set.range m.obj) : f.obj x = h.obj x := by
    obtain ⟨z, rfl⟩ := hx
    exact congrArg (fun k : E ⟶ L ↦ k.obj z) eq
  have bot : f.obj (fun _ ↦ False) = h.obj (fun _ ↦ False) := by
    have hb := freeRange m (fun _ ↦ False) (fun _ e ↦ e.elim)
    have e : Sup (fun _ : T → Prop ↦ False) = (fun _ ↦ False) :=
      funext fun i ↦ propext ((sup_predicate _ i).trans
        ⟨fun ⟨_, hf, _⟩ ↦ hf, False.elim⟩)
    exact agree _ (e ▸ hb)
  apply agree B
  apply ontoFree m
  intro i
  let a : PUnit.{u+1} → (free T).original.objects := fun _ j ↦ j = i
  obtain ⟨n, hn, _⟩ := lifts (point i) (d.base _ (baseExtend (K := free T) a))
    (pointTest f h attr atoms bot i)
  let z : PUnit.{u+1} → Prop := fun j ↦ j = PUnit.unit
  exact ⟨n.obj z, (congrArg (fun l : free PUnit.{u+1} ⟶ free T ↦ l.obj z) hn.2).trans
    (extendOne (K := free T) a PUnit.unit)⟩

/-- The common test for coproducts and equalizers. -/
theorem joinsOfTests {D : ClassOf.{u}} (d : Intermediate D)
    (test : ∀ {Y : FunctionalContext.{u}} {T : Type u} (a b : free T ⟶ Y), D a → D b →
      a.attr = b.attr → (∀ i : T, a.obj (fun j ↦ j = i) = b.obj (fun j ↦ j = i)) →
      ∀ B, a.obj B = b.obj B)
    (f : K ⟶ L) (df : D f) : PreservesJoins f.obj := by
  let a := extend (K := K) (id : K.original.objects → K.original.objects)
  let b := extend (K := L) f.obj
  have attr : (a ≫ f).attr = b.attr := by
    funext v
    exact congrArg Dual.mk (funext fun i ↦ propext (f.law i v))
  have atom (i) : (a ≫ f).obj (fun j ↦ j = i) = b.obj (fun j ↦ j = i) :=
    (congrArg f.obj (extendOne (K := K) id i)).trans (extendOne (K := L) f.obj i).symm
  intro S
  have eq := test (a ≫ f) b (d.comp a f (d.base _ (baseExtend (K := K) id)) df)
    (d.base b (baseExtend (K := L) f.obj)) attr atom S
  exact (congrArg f.obj (Revision.preservesJoins_id S)).trans eq

/-- Greatest, relative to the two-sided base. Test the whole object type at any subset. -/
theorem greatest {D : ClassOf.{u}} (d : Intermediate D) (all : AllEq D)
    (f : K ⟶ L) (df : D f) : PreservesJoins f.obj := by
  exact joinsOfTests d (freeTest d all) f df

/-- Transport an arrow class along the involutive transpose. -/
def opposite (D : ClassOf.{u}) : ClassOf.{u} :=
  fun X Y f ↦ @D (flipObj Y) (flipObj X) f.transpose

/-- The interval is invariant under transposition. -/
theorem dualBase {D : ClassOf.{u}} (d : Intermediate D) : Intermediate (opposite D) where
  base {X Y} f h := @d.base (flipObj Y) (flipObj X) f.transpose ⟨h.2, h.1⟩
  comp {X Y Z} f g hf hg :=
    @d.comp (flipObj Z) (flipObj Y) (flipObj X) g.transpose f.transpose hg hf

/-- Internal coequalizers with a literal uniqueness condition on arrows. -/
def AllCoeq (D : ClassOf.{u}) : Prop :=
  ∀ {X Y : FunctionalContext.{u}} (f h : X ⟶ Y), D f → D h →
    ∃ (E : FunctionalContext.{u}) (m : Y ⟶ E), D m ∧ f ≫ m = h ≫ m ∧
      ∀ {Z : FunctionalContext.{u}} (k : Y ⟶ Z), D k → f ≫ k = h ≫ k →
        ∃! n : E ⟶ Z, D n ∧ m ≫ n = k

/-- Swapping both components transports the entire universal property. -/
theorem dualEq (D : ClassOf.{u}) : AllEq (opposite D) ↔ AllCoeq D := by
  constructor
  · intro all X Y f h df dh
    obtain ⟨E, m, dm, e, l⟩ :=
      @all (flipObj Y) (flipObj X) f.transpose h.transpose df dh
    refine ⟨flipObj E, m.transpose, dm, congrArg Info.transpose e, ?_⟩
    intro Z k dk ek
    obtain ⟨n, hn, un⟩ := @l (flipObj Z) k.transpose dk (congrArg Info.transpose ek)
    exact ⟨n.transpose, ⟨hn.1, congrArg Info.transpose hn.2⟩,
      fun p hp ↦ congrArg Info.transpose (un p.transpose ⟨hp.1, congrArg Info.transpose hp.2⟩)⟩
  · intro all X Y f h df dh
    obtain ⟨E, m, dm, e, l⟩ :=
      @all (flipObj Y) (flipObj X) f.transpose h.transpose df dh
    refine ⟨flipObj E, m.transpose, dm, congrArg Info.transpose e, ?_⟩
    intro Z k dk ek
    obtain ⟨n, hn, un⟩ := @l (flipObj Z) k.transpose dk (congrArg Info.transpose ek)
    exact ⟨n.transpose, ⟨hn.1, congrArg Info.transpose hn.2⟩,
      fun p hp ↦ congrArg Info.transpose (un p.transpose ⟨hp.1, congrArg Info.transpose hp.2⟩)⟩

/-- Attribute joins give the greatest intermediate class with coequalizers. -/
theorem greatestDual : Intermediate attrSide.{u} ∧ AllCoeq attrSide.{u} ∧
    ∀ D : ClassOf.{u}, Intermediate D → AllCoeq D →
      ∀ {X Y} (f : X ⟶ Y), D f → attrSide f := by
  refine ⟨dualBase intermediateObj, (dualEq _).mp allObj, ?_⟩
  intro D d co X Y f df
  exact greatest (K := flipObj Y) (L := flipObj X) (dualBase d)
    ((dualEq _).mpr co) f.transpose df

/-- No proper intermediate enlargement retains both kinds of universal arrow. -/
theorem rigidity {D : ClassOf.{u}} (d : Intermediate D) (eq : AllEq D) (co : AllCoeq D)
    (f : K ⟶ L) : D f ↔ both f :=
  ⟨fun df ↦ ⟨greatest d eq f df, greatestDual.2.2 D d co f df⟩, d.base f⟩

/-- Two truth-value chains with total incidence. -/
def total : FunctionalContext.{0} :=
  ⟨ofContext (show Context Prop Prop from {
    incidence := fun _ _ ↦ True
    lower_left := fun _ _ ↦ trivial
    lower_right := fun _ _ ↦ trivial
    join_left := fun _ _ _ ↦ trivial
    join_right := fun _ _ _ ↦ trivial })⟩

/-- Constant top fails to preserve the empty join. -/
theorem strictSides :
    (∃ a : total ⟶ total, objSide a ∧ ¬ attrSide a) ∧
    (∃ b : total ⟶ total, attrSide b ∧ ¬ objSide b) := by
  have bad : ¬ PreservesJoins (fun _ : Prop ↦ True) := by
    intro h
    have e := h (fun _ ↦ False)
    have hf : Sup (image (fun _ : Prop ↦ True) (fun _ ↦ False)) ⊑ False :=
      sup_le _ (fun _ ⟨_, h', _⟩ ↦ h'.elim)
    rw [← e] at hf
    exact hf trivial
  exact ⟨⟨⟨id, fun _ ↦ True, fun _ _ ↦ Iff.rfl⟩, Revision.preservesJoins_id, bad⟩,
    ⟨⟨fun _ ↦ True, id, fun _ _ ↦ Iff.rfl⟩, Revision.preservesJoins_id, bad⟩⟩

end LimitsChecks.Boundary
end
