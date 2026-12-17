module

public import CharacterizationsChecks.Category

/-!
# The quotient on morphisms

The quotient type and its composition are constructed in Lean. Each quotient hom-set is in
explicit bijection with morphisms between the corresponding concept contexts. The retraction
maps are inverse in the quotient, and the comparison is natural.
-/

@[expose] public section

universe u v w x y z

namespace CharacterizationsChecks

open Lean.Order Lean.Order.PartialOrder

variable {X : Type u} {U : Type v} {Y : Type w} {V : Type x} {Z : Type y} {W : Type z}
variable [CompleteLattice X] [CompleteLattice U] [CompleteLattice Y] [CompleteLattice V]
variable [CompleteLattice Z] [CompleteLattice W]

namespace Context

theorem concept_F (I : Context X U) (a : I.Extent) :
    I.concept.F a = (⟨I.F a.val, I.FGF a.val⟩ : I.Intent) :=
  ofGalois_F (X := I.Extent) (U := I.Intent) _ _ _ a

theorem concept_G (I : Context X U) (t : I.Intent) :
    I.concept.G t = (⟨I.G t.val, I.GFG t.val⟩ : I.Extent) :=
  ofGalois_G (X := I.Extent) (U := I.Intent) _ _ _ t

theorem concept_c (I : Context X U) (a : I.Extent) : I.concept.c a = a := by
  change I.concept.G (I.concept.F a) = a
  exact (congrArg I.concept.G (I.concept_F a)).trans
    ((I.concept_G ⟨I.F a.val, I.FGF a.val⟩).trans (Subtype.ext a.property))

theorem concept_d (I : Context X U) (t : I.Intent) : I.concept.d t = t := by
  change I.concept.F (I.concept.G t) = t
  exact (congrArg I.concept.F (I.concept_G t)).trans
    ((I.concept_F ⟨I.G t.val, I.GFG t.val⟩).trans (Subtype.ext t.property))

end Context

namespace Hom

variable {I : Context X U} {J : Context Y V} {K : Context Z W}

def kernelSetoid (I : Context X U) (J : Context Y V) : Setoid (Hom I J) where
  r := Equivalent
  iseqv := {
    refl := fun a ↦ (equivalent_iff_map_eq a a).mpr rfl
    symm := fun h ↦ (equivalent_iff_map_eq _ _).mpr ((equivalent_iff_map_eq _ _).mp h).symm
    trans := fun h k ↦ (equivalent_iff_map_eq _ _).mpr
      (((equivalent_iff_map_eq _ _).mp h).trans ((equivalent_iff_map_eq _ _).mp k)) }

abbrev QHom (I : Context X U) (J : Context Y V) := Quotient (kernelSetoid I J)

def quotient (a : Hom I J) : QHom I J := Quotient.mk _ a

noncomputable def quotientMap (a : QHom I J) : Hom I.concept J.concept :=
  Quotient.lift map (fun _ _ h ↦ (equivalent_iff_map_eq _ _).mp h) a

noncomputable def quotientLift (a : Hom I.concept J.concept) : QHom I J := quotient (lift a)

theorem quotientMap_lift (a : Hom I.concept J.concept) :
    quotientMap (quotientLift a) = a := map_lift a

theorem quotientLift_map (a : QHom I J) : quotientLift (quotientMap a) = a := by
  refine Quotient.inductionOn a ?_
  intro b
  apply Quotient.sound
  exact (equivalent_iff_map_eq _ _).mpr (map_lift (map b))

/-- Proposition 4.12: full faithfulness, stated as the actual inverse laws on each hom-set. -/
theorem quotient_hom_bijection :
    (∀ a : Hom I.concept J.concept, quotientMap (quotientLift a) = a) ∧
      (∀ a : QHom I J, quotientLift (quotientMap a) = a) :=
  ⟨quotientMap_lift, quotientLift_map⟩

def quotientComp (b : QHom J K) (a : QHom I J) : QHom I K :=
  Quotient.liftOn₂ b a (fun b a ↦ quotient (comp b a))
    (fun _ _ _ _ hb ha ↦ Quotient.sound (equivalent_comp ha hb))

theorem quotient_id_comp (a : QHom I J) : quotientComp (quotient (id J)) a = a := by
  refine Quotient.inductionOn a ?_
  intro b
  exact congrArg quotient (id_comp b)

theorem quotient_comp_id (a : QHom I J) : quotientComp a (quotient (id I)) = a := by
  refine Quotient.inductionOn a ?_
  intro b
  exact congrArg quotient (comp_id b)

theorem quotient_assoc {T : Type u} {S : Type v} [CompleteLattice T] [CompleteLattice S]
    {H : Context T S} (a : QHom I J) (b : QHom J K) (c : QHom K H) :
    quotientComp c (quotientComp b a) = quotientComp (quotientComp c b) a := by
  refine Quotient.inductionOn a ?_
  intro a
  refine Quotient.inductionOn b ?_
  intro b
  refine Quotient.inductionOn c ?_
  intro c
  exact congrArg quotient (assoc a b c)

theorem quotientMap_comp (a : QHom I J) (b : QHom J K) :
    quotientMap (quotientComp b a) = comp (quotientMap b) (quotientMap a) := by
  refine Quotient.inductionOn a ?_
  intro a
  refine Quotient.inductionOn b ?_
  intro b
  exact map_comp a b

/-- The comparison r is a genuine isomorphism after quotienting. -/
theorem quotient_retraction_inverse (I : Context X U) :
    quotientComp (quotient (retract I)) (quotient (sectionMap I)) = quotient (id I.concept) ∧
      quotientComp (quotient (sectionMap I)) (quotient (retract I)) = quotient (id I) :=
  ⟨congrArg quotient (retract_section I), Quotient.sound (section_retract_equivalent I)⟩

/-- The naturality equation for the unit, proved in the actual quotient. -/
theorem quotient_unit_natural (a : Hom I J) :
    quotientComp (quotient (retract J)) (quotient a) =
      quotientComp (quotient (map a)) (quotient (retract I)) := by
  apply Quotient.sound
  constructor
  · intro x
    rw [J.concept_c, J.concept_c]
    exact Subtype.ext (normalized_invariant a.law x).symm
  · intro t
    change I.d (a.attr t.val) = I.d (I.d (a.attr t.val))
    exact (I.d_closure.idem _).symm

/-- When both closures are identities, representatives carry no remaining kernel ambiguity. -/
theorem equivalent_eq_of_closed (hc : ∀ a, J.c a = a) (hd : ∀ t, I.d t = t)
    (a b : Hom I J) : Equivalent a b ↔ a = b := by
  constructor
  · intro ⟨hf, hg⟩
    apply ext
    · apply funext
      intro x
      have he := hf x
      rw [hc, hc] at he
      exact he
    · apply funext
      intro t
      have he := hg t
      rw [hd, hd] at he
      exact he
  · intro h
    subst b
    exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

theorem section_retract_eq_of_closed (I : Context X U)
    (hc : ∀ a, I.c a = a) (hd : ∀ t, I.d t = t) :
    comp (sectionMap I) (retract I) = id I :=
  ext (funext hc) (funext hd)

theorem map_retract (I : Context X U) : map (retract I) = retract I.concept := by
  apply ext
  · exact funext (fun a ↦ congrArg I.concept.closeExtent (I.closeExtent_closed a))
  · exact funext (fun t ↦ I.closeIntent_closed t.val)

/-- The counit evaluates closed representatives. On closed contexts it is the canonical identity. -/
theorem counit_natural (hc : ∀ a, J.c a = a) (a : Hom I J) :
    comp (sectionMap J) (map a) = comp a (sectionMap I) := by
  apply ext
  · exact funext (fun x ↦ hc (a.obj x.val))
  · exact funext (fun t ↦ Subtype.ext (normalized_invariant
      ((transpose_infomorphism I J a.obj a.attr).mp a.law) t))

/-- First triangle identity, without treating a subtype carrier as literally its ambient type. -/
theorem quotient_first_triangle (I : Context X U) :
    comp (sectionMap I.concept) (quotientMap (quotient (retract I))) = id I.concept := by
  change comp (sectionMap I.concept) (map (retract I)) = id I.concept
  rw [map_retract]
  exact section_retract_eq_of_closed I.concept I.concept_c I.concept_d

/-- Second triangle identity, valid in the quotient (in particular on every closed context). -/
theorem quotient_second_triangle (I : Context X U) :
    quotientComp (quotient (sectionMap I)) (quotient (retract I)) = quotient (id I) :=
  (quotient_retraction_inverse I).2

end Hom

end CharacterizationsChecks
