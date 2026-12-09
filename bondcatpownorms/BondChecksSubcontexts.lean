module

public import BondChecksRevision
public import Mathlib.CategoryTheory.EpiMono

/-!
# Subcontexts, monics, and epics

Formalization of the two deferred subcontext fragments. Ordinary complete sublattices
and complete sublattices of a closure's fixed points are distinguished. The latter
use closed ambient joins, including the empty join. Cancellation is proved directly
from bond composition, then packaged as Mathlib `Mono` and `Epi` statements.
-/

@[expose] public section

universe u v w x

namespace BondChecks.Subcontexts
open CharacterizationsChecks Lean.Order Lean.Order.PartialOrder
open Lean.Order.CompleteLattice CategoryTheory

/-- Infimum in the project's predicate-based complete-lattice convention. -/
noncomputable def Inf {X : Type u} [Lean.Order.CompleteLattice X] (S : X → Prop) : X :=
  Sup (fun a ↦ ∀ b, S b → a ⊑ b)

theorem inf_le {X : Type u} [Lean.Order.CompleteLattice X] (S : X → Prop) {a : X} (ha : S a) :
    Inf S ⊑ a := sup_le _ (fun _ hb ↦ hb a ha)

theorem le_inf {X : Type u} [Lean.Order.CompleteLattice X] (S : X → Prop) {a : X}
    (ha : ∀ b, S b → a ⊑ b) : a ⊑ Inf S := le_sup _ ha

/-- A complete sublattice of `Fix c`, viewed as a subset of the ambient lattice.
The two closure fields include empty families. For `c = id` this is an ordinary
complete sublattice; for a context closure its joins need not be ambient joins. -/
structure FixedSublattice {X : Type u} [Lean.Order.CompleteLattice X] (c : X → X) where
  closure : Closure c
  carrier : X → Prop
  fixed : ∀ a, carrier a → c a = a
  sup_mem : ∀ S, (∀ a, S a → carrier a) → carrier (c (Sup S))
  inf_mem : ∀ S, (∀ a, S a → carrier a) → carrier (Inf S)

namespace FixedSublattice
variable {X : Type u} [Lean.Order.CompleteLattice X] {c : X → X}

/-- The subset carries the inherited order, rather than an independently chosen order. -/
def Carrier (M : FixedSublattice c) := {a : X // M.carrier a}

instance (M : FixedSublattice c) : Lean.Order.PartialOrder M.Carrier where
  rel a b := a.val ⊑ b.val
  rel_refl := rel_refl
  rel_trans := rel_trans
  rel_antisymm h k := Subtype.ext (rel_antisymm h k)

/-- Closing the ambient join constructs all joins on the sublattice. -/
noncomputable instance lattice (M : FixedSublattice c) :
    Lean.Order.CompleteLattice M.Carrier where
  toPartialOrder := inferInstance
  has_sup S := by
    let a := Sup (image (fun b : M.Carrier ↦ b.val) S)
    refine ⟨⟨c a, M.sup_mem _ (fun _ ⟨b, _, he⟩ ↦ he ▸ b.property)⟩, ?_⟩
    intro b
    constructor
    · intro h z hz
      change c a ⊑ b.val at h
      change z.val ⊑ b.val
      exact rel_trans (le_sup _ ⟨z, hz, rfl⟩) (rel_trans (M.closure.extensive a) h)
    · intro h
      change c a ⊑ b.val
      apply (M.closure.le_closed_iff (M.fixed b.val b.property)).mpr
      exact sup_le _ (fun _ ⟨z, hz, he⟩ ↦ he ▸ h z hz)

variable (M : FixedSublattice c)

/-- The join formula, without a nonempty-family restriction. -/
theorem sup_val (S : M.Carrier → Prop) :
    (Sup S).val = c (Sup (image (fun b : M.Carrier ↦ b.val) S)) := by
  let a := Sup (image (fun b : M.Carrier ↦ b.val) S)
  let b : M.Carrier := ⟨c a, M.sup_mem _ (fun _ ⟨z, _, he⟩ ↦ he ▸ z.property)⟩
  apply rel_antisymm
  · change Sup S ⊑ b
    apply Lean.Order.sup_le S
    intro z hz
    change z.val ⊑ c a
    exact rel_trans (le_sup _ ⟨z, hz, rfl⟩) (M.closure.extensive a)
  · apply (M.closure.le_closed_iff (M.fixed (Sup S).val (Sup S).property)).mpr
    exact sup_le _ (fun _ ⟨z, hz, he⟩ ↦ he ▸ le_sup S hz)

/-- Meets in the sublattice are ambient meets, also for the empty family. -/
theorem inf_val (S : M.Carrier → Prop) :
    (Inf S).val = Inf (image (fun b : M.Carrier ↦ b.val) S) := by
  let b : M.Carrier :=
    ⟨Inf (image (fun z : M.Carrier ↦ z.val) S),
      M.inf_mem _ (fun _ ⟨z, _, he⟩ ↦ he ▸ z.property)⟩
  apply rel_antisymm
  · apply le_inf
    intro _ ⟨z, hz, he⟩
    exact he ▸ inf_le S hz
  · change b ⊑ Inf S
    apply le_inf S
    intro z hz
    change Inf (image (fun z : M.Carrier ↦ z.val) S) ⊑ z.val
    exact inf_le _ ⟨z, hz, rfl⟩

theorem bottom_val :
    (Sup (fun _ : M.Carrier ↦ False)).val = c (Sup (fun _ : X ↦ False)) := by
  rw [M.sup_val]
  congr 1
  exact sup_congr (fun _ ↦ ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ h.elim⟩)

theorem top_val :
    (Inf (fun _ : M.Carrier ↦ False)).val = Inf (fun _ : X ↦ False) := by
  rw [M.inf_val]
  unfold Inf
  apply sup_congr
  intro a
  constructor
  · intro h b hb
    exact hb.elim
  · intro h b ⟨_, hb, _⟩
    exact hb.elim

end FixedSublattice

/-- The identity closure makes the ordinary and fixed-point cases explicit instances
of the same construction; no context closure is imposed on an ordinary sublattice. -/
theorem identityClosure {X : Type u} [Lean.Order.CompleteLattice X] : Closure (fun a : X ↦ a) where
  extensive _ := rel_refl
  mono _ _ h := h
  idem _ := rfl

variable {X : Type u} {U : Type v} {M : Type w} {Y : Type x}
variable [Lean.Order.CompleteLattice X] [Lean.Order.CompleteLattice U]
variable [Lean.Order.CompleteLattice M] [Lean.Order.CompleteLattice Y]

/-- Restriction along an inherited-order inclusion, with its join law proved separately. -/
def restrictObject (I : Context X U) (e : M → X) (he : monotone e)
    (hj : ∀ S t, (∀ a, S a → I.incidence (e a) t) → I.incidence (e (Sup S)) t) :
    Context M U where
  incidence a t := I.incidence (e a) t
  lower_left h hb := I.lower_left (he _ _ h) hb
  lower_right := I.lower_right
  join_left := hj
  join_right a S h := I.join_right (e a) S h

/-- Same attribute carrier and identical rows: both bond closure conditions follow. -/
def inclusionBond (I : Context X U) (J : Context M U) (e : M → X)
    (h : ∀ a t, J.incidence a t ↔ I.incidence (e a) t) : Bond J I where
  rel := J
  row_closed a := by
    have hf : J.F a = I.F (e a) := sup_congr (h a)
    rw [hf]
    exact I.FGF (e a)
  col_closed := J.GFG

/-- The row generator is the original `F`, while the column generator is `G` of
the restricted context. Both are statements about the actual bond's generators. -/
theorem inclusion_generators (I : Context X U) (J : Context M U) (e : M → X)
    (h : ∀ a t, J.incidence a t ↔ I.incidence (e a) t) :
    (∀ a, (inclusionBond I J e h).rel.F a = I.F (e a)) ∧
    (∀ t, (inclusionBond I J e h).rel.G t = J.G t) :=
  ⟨fun a ↦ sup_congr (h a), fun _ ↦ rfl⟩

/-- Pointwise identity behind the author's direct monicity proof. -/
theorem inclusion_postcompose (I : Context X U) (J : Context M U) (e : M → X)
    (h : ∀ a t, J.incidence a t ↔ I.incidence (e a) t)
    {V : Type x} [Lean.Order.CompleteLattice V] {H : Context Y V} (R : Bond H J) (a : Y) (t : U) :
    (Bond.comp (inclusionBond I J e h) R).rel.incidence a t ↔ R.rel.incidence a t := by
  rw [Bond.comp_incidence]
  change J.incidence (J.G (R.rel.F a)) t ↔ R.rel.incidence a t
  rw [J.incidence_iff_le_F]
  change t ⊑ J.d (R.rel.F a) ↔ R.rel.incidence a t
  rw [R.row_closed, R.rel.incidence_iff_le_F]

/-- Cancellation for all incoming raw bonds, with arbitrary lattice carriers. -/
theorem inclusion_cancel (I : Context X U) (J : Context M U) (e : M → X)
    (h : ∀ a t, J.incidence a t ↔ I.incidence (e a) t)
    {V : Type x} [Lean.Order.CompleteLattice V] {H : Context Y V} (R Q : Bond H J)
    (hc : Bond.comp (inclusionBond I J e h) R = Bond.comp (inclusionBond I J e h) Q) :
    R = Q := by
  apply Bond.ext
  intro a t
  exact (inclusion_postcompose I J e h R a t).symm.trans
    ((congrArg (fun B ↦ B.rel.incidence a t) hc).to_iff.trans
      (inclusion_postcompose I J e h Q a t))

/-- Restriction to an ordinary complete object sublattice (first proposition). -/
noncomputable def ordinaryObjectContext (I : Context X U)
    (S : FixedSublattice (fun a : X ↦ a)) :
    @Context S.Carrier U (S.lattice) _ := by
  apply restrictObject I (fun a ↦ a.val) (fun _ _ h ↦ h)
  intro T t h
  rw [S.sup_val]
  exact I.join_left _ t (fun _ ⟨a, ha, he⟩ ↦ he ▸ h a ha)

/-- Restriction to a complete sublattice of closed extents (fourth proposition). -/
noncomputable def closedObjectContext (I : Context X U) (S : FixedSublattice I.c) :
    @Context S.Carrier U (S.lattice) _ := by
  apply restrictObject I (fun a ↦ a.val) (fun _ _ h ↦ h)
  intro T t h
  rw [S.sup_val]
  apply (I.close_left _ t).mpr
  exact I.join_left _ t (fun _ ⟨a, ha, he⟩ ↦ he ▸ h a ha)

/-- The ordinary restricted incidence is a bond with the stated direction. -/
noncomputable def ordinaryObjectBond (I : Context X U)
    (S : FixedSublattice (fun a : X ↦ a)) :
    @Bond S.Carrier U X U (S.lattice) _ _ _
      (ordinaryObjectContext I S) I :=
  inclusionBond I (ordinaryObjectContext I S) (fun a ↦ a.val) (fun _ _ ↦ Iff.rfl)

/-- The closed-extent restricted incidence is a bond with the same direction. -/
noncomputable def closedObjectBond (I : Context X U) (S : FixedSublattice I.c) :
    @Bond S.Carrier U X U (S.lattice) _ _ _ (closedObjectContext I S) I :=
  inclusionBond I (closedObjectContext I S) (fun a ↦ a.val) (fun _ _ ↦ Iff.rfl)

/-- The ordinary relation is exactly the restriction, not merely isomorphic to it. -/
theorem ordinaryObject_incidence (I : Context X U) (S : FixedSublattice (fun a : X ↦ a))
    (a : S.Carrier) (t : U) :
    (ordinaryObjectBond I S).rel.incidence a t ↔ I.incidence a.val t := Iff.rfl

/-- The closed-extent relation is exactly the same restriction. -/
theorem closedObject_incidence (I : Context X U) (S : FixedSublattice I.c)
    (a : S.Carrier) (t : U) :
    (closedObjectBond I S).rel.incidence a t ↔ I.incidence a.val t := Iff.rfl

/-- Both generator formulas for the ordinary object restriction, including its
ambient column join. The join is taken over the restricted column, not the full column. -/
theorem ordinaryObject_generators (I : Context X U)
    (S : FixedSublattice (fun a : X ↦ a)) :
    (∀ a, (ordinaryObjectBond I S).rel.F a = I.F a.val) ∧
    (∀ t, ((ordinaryObjectBond I S).rel.G t).val =
      Sup (image (fun a : S.Carrier ↦ a.val) (fun a ↦ I.incidence a.val t))) := by
  constructor
  · intro a
    exact (inclusion_generators I (ordinaryObjectContext I S) (fun a ↦ a.val)
      (fun _ _ ↦ Iff.rfl)).1 a
  · intro t
    exact S.sup_val (fun a ↦ I.incidence a.val t)

/-- The closed-extent column formula contains `c` of the ambient restricted-column
join. This does not silently assume that the sublattice preserves ambient joins. -/
theorem closedObject_generators (I : Context X U) (S : FixedSublattice I.c) :
    (∀ a, (closedObjectBond I S).rel.F a = I.F a.val) ∧
    (∀ t, ((closedObjectBond I S).rel.G t).val =
      I.c (Sup (image (fun a : S.Carrier ↦ a.val) (fun a ↦ I.incidence a.val t)))) := by
  constructor
  · intro a
    exact (inclusion_generators I (closedObjectContext I S) (fun a ↦ a.val)
      (fun _ _ ↦ Iff.rfl)).1 a
  · intro t
    exact S.sup_val (fun a ↦ I.incidence a.val t)

/-- Same object carrier and identical columns: the attribute restriction is a bond
from the ambient context to the restricted context, reversing the object-side arrow. -/
def projectionBond (I : Context X U) (J : Context X M) (e : M → U)
    (h : ∀ a t, J.incidence a t ↔ I.incidence a (e t)) : Bond I J :=
  (inclusionBond I.transpose J.transpose e (fun t a ↦ h a t)).transpose

/-- General attribute restrictions retain the ambient columns; their rows belong to
    the restricted context, without any assumption on ambient joins. -/
theorem projection_generators (I : Context X U) (J : Context X M) (e : M → U)
    (h : ∀ a t, J.incidence a t ↔ I.incidence a (e t)) :
    (∀ t, (projectionBond I J e h).rel.G t = I.G (e t)) ∧
    (∀ a, (projectionBond I J e h).rel.F a = J.F a) :=
  inclusion_generators I.transpose J.transpose e (fun t a ↦ h a t)

/-- The author's direct epicity calculation: source closure absorbs the composite. -/
theorem projection_precompose (I : Context X U) (J : Context X M) (e : M → U)
    (h : ∀ a t, J.incidence a t ↔ I.incidence a (e t))
    {V : Type x} [Lean.Order.CompleteLattice V] {H : Context Y V} (R : Bond J H)
    (a : X) (t : V) :
    (Bond.comp R (projectionBond I J e h)).rel.incidence a t ↔ R.rel.incidence a t := by
  rw [Bond.comp_incidence]
  exact R.absorb_left a t

/-- The new manuscript proof obtains precomposition invariance by transposing
    the general postcomposition identity, then taking the converse back. -/
theorem projection_precompose_transpose (I : Context X U) (J : Context X M) (e : M → U)
    (h : ∀ a t, J.incidence a t ↔ I.incidence a (e t))
    {V : Type x} [Lean.Order.CompleteLattice V] {H : Context Y V} (R : Bond J H)
    (a : X) (t : V) :
    (Bond.comp R (projectionBond I J e h)).rel.incidence a t ↔ R.rel.incidence a t := by
  change (Bond.comp R (projectionBond I J e h)).transpose.rel.incidence t a ↔
    R.transpose.rel.incidence t a
  rw [Bond.transpose_comp]
  exact inclusion_postcompose I.transpose J.transpose e (fun t a ↦ h a t) R.transpose t a

/-- Direct cancellation for all outgoing raw bonds. -/
theorem projection_cancel (I : Context X U) (J : Context X M) (e : M → U)
    (h : ∀ a t, J.incidence a t ↔ I.incidence a (e t))
    {V : Type x} [Lean.Order.CompleteLattice V] {H : Context Y V} (R Q : Bond J H)
    (hc : Bond.comp R (projectionBond I J e h) = Bond.comp Q (projectionBond I J e h)) :
    R = Q := by
  apply Bond.ext
  intro a t
  exact (projection_precompose I J e h R a t).symm.trans
    ((congrArg (fun B ↦ B.rel.incidence a t) hc).to_iff.trans
      (projection_precompose I J e h Q a t))

/-- The second epicity proof in the fragment: transpose, cancel a monic, transpose back. -/
theorem projection_cancel_transpose (I : Context X U) (J : Context X M) (e : M → U)
    (h : ∀ a t, J.incidence a t ↔ I.incidence a (e t))
    {V : Type x} [Lean.Order.CompleteLattice V] {H : Context Y V} (R Q : Bond J H)
    (hc : Bond.comp R (projectionBond I J e h) = Bond.comp Q (projectionBond I J e h)) :
    R = Q := by
  have ht := congrArg Bond.transpose hc
  rw [Bond.transpose_comp, Bond.transpose_comp] at ht
  have hr := inclusion_cancel I.transpose J.transpose e (fun t a ↦ h a t)
    R.transpose Q.transpose ht
  exact congrArg Bond.transpose hr

/-- Ordinary attribute subcontexts are transposes of ordinary object subcontexts. -/
noncomputable def ordinaryAttributeContext (I : Context X U)
    (S : FixedSublattice (fun t : U ↦ t)) : Context X S.Carrier :=
  (ordinaryObjectContext I.transpose S).transpose

/-- The transpose object closure is exactly the original attribute closure. -/
theorem transpose_object_closure (I : Context X U) : I.transpose.c = I.d := rfl

/-- Closed-intent subcontexts use `d`, not the object closure `c`. -/
noncomputable def closedAttributeContext (I : Context X U) (S : FixedSublattice I.d) :
    @Context X S.Carrier _ S.lattice := by
  exact @Context.transpose S.Carrier X S.lattice _ (closedObjectContext I.transpose S)

/-- Bond from the ambient context to its ordinary attribute restriction. -/
noncomputable def ordinaryAttributeBond (I : Context X U)
    (S : FixedSublattice (fun t : U ↦ t)) : Bond I (ordinaryAttributeContext I S) :=
  projectionBond I (ordinaryAttributeContext I S) (fun t ↦ t.val) (fun _ _ ↦ Iff.rfl)

/-- Bond from the ambient context to its closed-intent restriction. -/
noncomputable def closedAttributeBond (I : Context X U) (S : FixedSublattice I.d) :
    Bond I (closedAttributeContext I S) :=
  projectionBond I (closedAttributeContext I S) (fun t ↦ t.val) (fun _ _ ↦ Iff.rfl)

theorem ordinaryAttribute_incidence (I : Context X U)
    (S : FixedSublattice (fun t : U ↦ t)) (a : X) (t : S.Carrier) :
    (ordinaryAttributeBond I S).rel.incidence a t ↔ I.incidence a t.val := Iff.rfl

theorem closedAttribute_incidence (I : Context X U) (S : FixedSublattice I.d)
    (a : X) (t : S.Carrier) :
    (closedAttributeBond I S).rel.incidence a t ↔ I.incidence a t.val := Iff.rfl

theorem ordinaryAttribute_transpose (I : Context X U)
    (S : FixedSublattice (fun t : U ↦ t)) :
    (ordinaryAttributeBond I S).transpose = ordinaryObjectBond I.transpose S := rfl

theorem closedAttribute_transpose (I : Context X U) (S : FixedSublattice I.d) :
    (closedAttributeBond I S).transpose = closedObjectBond I.transpose S := rfl

/-- Attribute-side generator formulas dual to the ordinary object restriction. -/
theorem ordinaryAttribute_generators (I : Context X U)
    (S : FixedSublattice (fun t : U ↦ t)) :
    (∀ t, (ordinaryAttributeBond I S).rel.G t = I.G t.val) ∧
    (∀ a, ((ordinaryAttributeBond I S).rel.F a).val =
      Sup (image (fun t : S.Carrier ↦ t.val) (fun t ↦ I.incidence a t.val))) :=
  ordinaryObject_generators I.transpose S

/-- Closed-intent row joins use `d` of the ambient restricted-row join. -/
theorem closedAttribute_generators (I : Context X U) (S : FixedSublattice I.d) :
    (∀ t, (closedAttributeBond I S).rel.G t = I.G t.val) ∧
    (∀ a, ((closedAttributeBond I S).rel.F a).val =
      I.d (Sup (image (fun t : S.Carrier ↦ t.val) (fun t ↦ I.incidence a t.val)))) :=
  closedObject_generators I.transpose S

section
variable {X U M : Type u}
variable [Lean.Order.CompleteLattice X] [Lean.Order.CompleteLattice U]
variable [Lean.Order.CompleteLattice M]
open BondChecks.Categorical

/-- The pointwise cancellation argument supplies the actual Mathlib monomorphism. -/
theorem inclusion_mono (I : Context X U) (J : Context M U) (e : M → X)
    (h : ∀ a t, J.incidence a t ↔ I.incidence (e a) t) :
    @Mono LatticeContext.{u} _ (ofContext J) (ofContext I) (inclusionBond I J e h) where
  right_cancellation R Q hc := inclusion_cancel I J e h R Q hc

/-- Direct source-closure cancellation supplies the actual Mathlib epimorphism. -/
theorem projection_epi (I : Context X U) (J : Context X M) (e : M → U)
    (h : ∀ a t, J.incidence a t ↔ I.incidence a (e t)) :
    @Epi LatticeContext.{u} _ (ofContext I) (ofContext J) (projectionBond I J e h) where
  left_cancellation R Q hc := projection_cancel I J e h R Q hc

/-- Corollary `cor:subcontexts:object-restriction-monic`. -/
theorem ordinaryObject_mono (I : Context X U) (S : FixedSublattice (fun a : X ↦ a)) :
    @Mono LatticeContext.{u} _ (ofContext (ordinaryObjectContext I S)) (ofContext I)
      (ordinaryObjectBond I S) :=
  inclusion_mono I (ordinaryObjectContext I S) (fun a ↦ a.val) (fun _ _ ↦ Iff.rfl)

/-- Proposition `prop:subcontexts:closed-extent-monic`. -/
theorem closedObject_mono (I : Context X U) (S : FixedSublattice I.c) :
    @Mono LatticeContext.{u} _ (ofContext (closedObjectContext I S)) (ofContext I)
      (closedObjectBond I S) :=
  inclusion_mono I (closedObjectContext I S) (fun a ↦ a.val) (fun _ _ ↦ Iff.rfl)

/-- Proposition `prop:subcontexts-epi:epic`, using the direct calculation. -/
theorem ordinaryAttribute_epi (I : Context X U) (S : FixedSublattice (fun t : U ↦ t)) :
    @Epi LatticeContext.{u} _ (ofContext I) (ofContext (ordinaryAttributeContext I S))
      (ordinaryAttributeBond I S) :=
  projection_epi I (ordinaryAttributeContext I S) (fun t ↦ t.val) (fun _ _ ↦ Iff.rfl)

/-- Proposition `prop:subcontexts-epi:closed-epic`, using the transposed monicity proof. -/
theorem closedAttribute_epi (I : Context X U) (S : FixedSublattice I.d) :
    @Epi LatticeContext.{u} _ (ofContext I) (ofContext (closedAttributeContext I S))
      (closedAttributeBond I S) where
  left_cancellation R Q hc :=
    projection_cancel_transpose I (closedAttributeContext I S) (fun t ↦ t.val)
      (fun _ _ ↦ Iff.rfl) R Q hc

end

namespace Regression

/-- Total incidence has a nontrivial closure on the existing three-element lattice. -/
def totalContext : Context Three Three where
  incidence _ _ := True
  lower_left _ _ := trivial
  lower_right _ _ := trivial
  join_left _ _ _ := trivial
  join_right _ _ _ := trivial

theorem total_F (a : Three) : totalContext.F a = Three.hi := by
  apply rel_antisymm
  · cases totalContext.F a <;> trivial
  · exact le_sup _ trivial

theorem total_G (t : Three) : totalContext.G t = Three.hi := by
  apply rel_antisymm
  · cases totalContext.G t <;> trivial
  · exact le_sup _ trivial

theorem total_c (a : Three) : totalContext.c a = Three.hi := total_G _

/-- A valid complete sublattice of fixed points whose bottom is not the ambient bottom. -/
def topSublattice : FixedSublattice totalContext.c where
  closure := totalContext.c_closure
  carrier a := a = Three.hi
  fixed a ha := (total_c a).trans ha.symm
  sup_mem _ _ := total_c _
  inf_mem S h := by
    apply rel_antisymm
    · cases Inf S <;> trivial
    · exact le_inf S (fun b hb ↦ by rw [h b hb]; exact rel_refl)

/-- Kernel-checked regression for the empty-join distinction in a closed sublattice. -/
theorem closed_bottom_not_ambient :
    (Sup (fun _ : topSublattice.Carrier ↦ False)).val ≠
      Sup (fun _ : Three ↦ False) := by
  rw [topSublattice.bottom_val, total_c]
  intro h
  have hh : Three.hi ⊑ Three.lo := by
    rw [h]
    exact Lean.Order.sup_le _ (fun _ hx ↦ hx.elim)
  exact hh

end Regression
end BondChecks.Subcontexts
