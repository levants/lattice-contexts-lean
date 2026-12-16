module

public import LimitsChecks.QuotientColumns
public import LimitsChecks.Categorical
public import Mathlib.Logic.Function.Coequalizer

/-! # Equalizers of unrestricted infomorphisms

The functional category here is `FunctionalContext`. Neither component of a test arrow
is required to preserve order or joins.
-/

@[expose] public section
noncomputable section
universe u
namespace LimitsChecks.UnrestrictedEqualizers
open CharacterizationsChecks BondChecks BondChecks.Categorical CategoryTheory CategoryTheory.Limits
open Lean.Order Lean.Order.PartialOrder

variable {K L : FunctionalContext.{u}} (f h : K ⟶ L)

abbrev Objects := {a : K.original.objects // f.obj a = h.obj a}
abbrev Attributes := Function.Coequalizer f.attr h.attr
abbrev q := Function.Coequalizer.mk f.attr h.attr

/-- Incidence restricted to equalizing objects descends through the set coequalizer. -/
def column : Attributes f h → Set (Objects f h) :=
  Function.Coequalizer.desc _ _ (fun t ↦ {a | K.original.context.incidence a.val t}) (by
    funext v
    apply Set.ext
    intro a
    exact (f.law a.val v).trans (a.property ▸ (h.law a.val v).symm))

theorem quotient_incidence (a : Objects f h) (t : K.original.attributes) :
    a ∈ column f h (q f h t) ↔ K.original.context.incidence a.val t := Iff.rfl

theorem intersections : QuotientColumns.Intersections (column f h) := by
  intro S
  let rep (z : {x : Attributes f h // S x}) :=
    ((Function.Coequalizer.mk_surjective f.attr h.attr) z.val).choose
  have hr (z : {x : Attributes f h // S x}) : q f h (rep z) = z.val :=
    ((Function.Coequalizer.mk_surjective f.attr h.attr) z.val).choose_spec
  refine ⟨q f h (iSup rep), Set.ext (fun a ↦ ?_)⟩
  rw [quotient_incidence, incidence_iSup_right]
  constructor
  · intro all x hx
    have e : q f h (rep ⟨x, hx⟩) = x := hr ⟨x, hx⟩
    rw [← e]
    exact all ⟨x, hx⟩
  · intro all z
    apply (quotient_incidence f h a _).mp
    rw [hr]
    exact all z.val z.property

instance attributeLattice : Lean.Order.CompleteLattice (Attributes f h) :=
  QuotientColumns.completeLattice _ (intersections f h)

/-- The sole hypothesis on the object carrier includes closure under the empty join. -/
def ClosedUnderJoins : Prop :=
  ∀ S : K.original.objects → Prop, (∀ a, S a → f.obj a = h.obj a) →
    f.obj (Sup S) = h.obj (Sup S)

variable (hc : ClosedUnderJoins f h)

def objectSystem : JoinClosed (id : K.original.objects → K.original.objects) where
  closure := ⟨fun _ ↦ rel_refl, fun _ _ e ↦ e, fun _ ↦ rfl⟩
  mem a := f.obj a = h.obj a
  fixed _ _ := rfl
  joins := hc

/-- The descended incidence is a Galois ideal for the specified carrier orders. -/
def context : Context (objectSystem f h hc).Carrier (Attributes f h) where
  incidence a x := a ∈ column f h x
  lower_left := by
    intro a b x hab hb
    obtain ⟨t, rfl⟩ := Function.Coequalizer.mk_surjective _ _ x
    exact K.original.context.lower_left hab hb
  lower_right := by
    intro a x y hxy hy
    exact hxy.1 hy
  join_left := by
    intro S x all
    obtain ⟨t, rfl⟩ := Function.Coequalizer.mk_surjective _ _ x
    change K.original.context.incidence (Sup S).val t
    rw [(objectSystem f h hc).sup_val]
    exact K.original.context.join_left _ t (fun _ ⟨a, ha, he⟩ ↦ he ▸ all a ha)
  join_right := by
    intro a S all
    rw [QuotientColumns.sup_column (column f h) (intersections f h) S]
    exact all

def equalizerObject : FunctionalContext.{u} := ⟨ofContext (context f h hc)⟩

def inclusion : equalizerObject f h hc ⟶ K where
  obj := Subtype.val
  attr := q f h
  law := quotient_incidence f h

def fork : Fork f h :=
  Fork.ofι (f := f) (g := h) (inclusion f h hc) (by
    apply Info.ext
    · exact funext (fun a ↦ a.property)
    · exact funext (Function.Coequalizer.condition _ _))

variable {Z : FunctionalContext.{u}} (k : Z ⟶ K) (hk : k ≫ f = k ≫ h)

def lift : Z ⟶ equalizerObject f h hc where
  obj a := ⟨k.obj a, congrArg (fun l : Z ⟶ L ↦ l.obj a) hk⟩
  attr := Function.Coequalizer.desc _ _ k.attr
    (funext (fun v ↦ congrArg (fun l : Z ⟶ L ↦ l.attr v) hk))
  law := by
    intro a x
    obtain ⟨t, rfl⟩ := Function.Coequalizer.mk_surjective _ _ x
    exact k.law a t

theorem factorization : lift f h hc k hk ≫ inclusion f h hc = k := Info.ext rfl rfl

theorem unique (n : Z ⟶ equalizerObject f h hc) (hn : n ≫ inclusion f h hc = k) :
    n = lift f h hc k hk := by
  apply Info.ext
  · exact funext (fun a ↦ Subtype.ext (congrArg (fun l : Z ⟶ K ↦ l.obj a) hn))
  · funext x
    obtain ⟨t, rfl⟩ := Function.Coequalizer.mk_surjective _ _ x
    exact congrArg (fun l : Z ⟶ K ↦ l.attr t) hn

/-- The actual fork with the inclusion and quotient map is limiting in LTInfo. -/
def isLimit : IsLimit (fork f h hc) :=
  Fork.IsLimit.mk _ (fun s ↦ lift f h hc s.ι s.condition)
    (fun s ↦ factorization f h hc s.ι s.condition)
    (fun s n hn ↦ unique f h hc s.ι s.condition n hn)

theorem closedOfInjective (inj : Function.Injective L.original.context.F) :
    ClosedUnderJoins f h := by
  intro S eqOn
  have row (k : K ⟶ L) (v : L.original.attributes) :
      L.original.context.incidence (k.obj (Sup S)) v ↔
        ∀ a, S a → L.original.context.incidence (k.obj a) v := by
    rw [← k.law]
    exact ⟨fun hi a ha ↦ (k.law a v).mp (K.original.context.lower_left (le_sup S ha) hi),
      fun all ↦ K.original.context.join_left S _ (fun a ha ↦ (k.law a v).mpr (all a ha))⟩
  apply inj
  apply sup_congr
  intro v
  rw [row f, row h]
  exact forall_congr' (fun a ↦ forall_congr' (fun ha ↦ by rw [eqOn a ha]))

theorem hasEqualizerOfInjective (inj : Function.Injective L.original.context.F) :
    HasEqualizer f h :=
  ⟨⟨fork f h (closedOfInjective f h inj), isLimit f h (closedOfInjective f h inj)⟩⟩

end LimitsChecks.UnrestrictedEqualizers
end
