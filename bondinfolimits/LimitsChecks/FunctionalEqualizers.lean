module

public import LimitsChecks.FunctionalCarriers

/-! # Equalizers of join-preserving infomorphisms
The equalizer restricts both incidence carriers. Its arrow uses the inclusion on objects and the
least upper approximation in the attribute carrier; the factor uses corestriction and restriction.
-/

@[expose] public section
universe u
namespace LimitsChecks.Categorical
open CharacterizationsChecks BondChecks BondChecks.Categorical CategoryTheory CategoryTheory.Limits
open Lean.Order Lean.Order.PartialOrder

variable {K L : JoinContext.{u}} (f h : K ⟶ L)

/-- Every row indexed by an equalizing object has its ambient generator in the attribute carrier. -/
theorem joinEqualizer_row (a : (objectCarrier f.obj_joins h.obj_joins).Carrier) :
    residual f.hom.attr (K.original.context.F a.val) =
      residual h.hom.attr (K.original.context.F a.val) := by
  exact (residual_F f.hom.law a.val).trans
    ((congrArg L.original.context.F a.property).trans (residual_F h.hom.law a.val).symm)

/-- Restricted incidence on the object equalizer and the attribute coequalizer. -/
noncomputable def joinEqualizerContext :
    Context (objectCarrier f.obj_joins h.obj_joins).Carrier
      (attributeCarrier f.attr_joins h.attr_joins) where
  incidence a w := K.original.context.incidence a.val w.val
  lower_left hab hb := K.original.context.lower_left hab hb
  lower_right hvw hw := K.original.context.lower_right hvw hw
  join_left S t hs := by
    rw [(objectCarrier f.obj_joins h.obj_joins).sup_val]
    exact K.original.context.join_left _ t.val (fun _ ⟨a, ha, he⟩ ↦ he ▸ hs a ha)
  join_right a S hs := by
    let row : attributeCarrier f.attr_joins h.attr_joins :=
      ⟨K.original.context.F a.val, joinEqualizer_row f h a⟩
    apply (K.original.context.incidence_iff_le_F _ _).mpr
    change Sup S ⊑ row
    apply Lean.Order.sup_le S
    exact fun w hw ↦ (K.original.context.incidence_iff_le_F _ _).mp (hs w hw)

noncomputable def joinEqualizerObject : JoinContext.{u} :=
  ⟨ofContext (joinEqualizerContext f h)⟩

noncomputable def joinEqualizerι : joinEqualizerObject f h ⟶ K where
  hom := {
    obj := Subtype.val
    attr := attributeQuotient f.attr_joins h.attr_joins
    law := by
      intro a t
      let row : attributeCarrier f.attr_joins h.attr_joins :=
        ⟨K.original.context.F a.val, joinEqualizer_row f h a⟩
      exact (K.original.context.incidence_iff_le_F _ _).trans
        ((attributeAdj f.attr_joins h.attr_joins t row).trans
          (K.original.context.incidence_iff_le_F _ _).symm) }
  obj_joins := objectInclusion_joins f.obj_joins h.obj_joins
  attr_joins := adjunction_preservesJoins (attributeAdj f.attr_joins h.attr_joins)

noncomputable def joinEqualizerFork : Fork f h :=
  Fork.ofι (f := f) (g := h) (joinEqualizerι f h) (by
    apply JoinArrow.ext
    apply Info.ext
    · exact funext (fun a ↦ a.property)
    · exact funext (attributeEqualizes f.attr_joins h.attr_joins))

variable {Z : JoinContext.{u}} (k : Z ⟶ K) (hk : k ≫ f = k ≫ h)

/-- The unique factor corestricts the object map and restricts the attribute map. -/
noncomputable def joinEqualizerLift : Z ⟶ joinEqualizerObject f h := by
  have ho (x : Z.original.objects) : f.hom.obj (k.hom.obj x) = h.hom.obj (k.hom.obj x) :=
    congrArg (fun l : Z ⟶ L ↦ l.hom.obj x) hk
  have ha (v : L.original.attributes) : k.hom.attr (f.hom.attr v) = k.hom.attr (h.hom.attr v) :=
    congrArg (fun l : Z ⟶ L ↦ l.hom.attr v) hk
  exact {
    hom := {
      obj := fun x ↦ ⟨k.hom.obj x, ho x⟩
      attr := fun w ↦ k.hom.attr w.val
      law := fun x w ↦ k.hom.law x w.val }
    obj_joins := objectFactor_joins f.obj_joins h.obj_joins k.obj_joins ho
    attr_joins := attributeFactor_joins f.attr_joins h.attr_joins k.attr_joins ha }

theorem joinEqualizer_factorization : joinEqualizerLift f h k hk ≫ joinEqualizerι f h = k := by
  apply JoinArrow.ext
  apply Info.ext
  · rfl
  · exact funext (attributeFactor_comp f.attr_joins h.attr_joins k.attr_joins
      (fun v ↦ congrArg (fun l : Z ⟶ L ↦ l.hom.attr v) hk))

theorem joinEqualizer_unique (m : Z ⟶ joinEqualizerObject f h)
    (hm : m ≫ joinEqualizerι f h = k) : m = joinEqualizerLift f h k hk := by
  apply JoinArrow.ext
  apply Info.ext
  · exact funext (fun x ↦ Subtype.ext (congrArg (fun l : Z ⟶ K ↦ l.hom.obj x) hm))
  · exact attributeFactor_unique f.attr_joins h.attr_joins m.hom.attr
      (fun t ↦ congrArg (fun l : Z ⟶ K ↦ l.hom.attr t) hm)

noncomputable def joinEqualizerIsLimit : IsLimit (joinEqualizerFork f h) :=
  Fork.IsLimit.mk _ (fun s ↦ joinEqualizerLift f h s.ι s.condition)
    (fun s ↦ joinEqualizer_factorization f h s.ι s.condition)
    (fun s m hm ↦ joinEqualizer_unique f h s.ι s.condition m hm)

noncomputable instance joinHasEqualizer : HasEqualizer f h :=
  ⟨⟨joinEqualizerFork f h, joinEqualizerIsLimit f h⟩⟩

noncomputable instance joinEqualizers : HasEqualizers JoinContext.{u} :=
  hasEqualizers_of_hasLimit_parallelPair JoinContext

noncomputable instance joinComplete : HasLimitsOfSize.{u, u} JoinContext.{u} :=
  has_limits_of_hasEqualizers_and_products

end LimitsChecks.Categorical
