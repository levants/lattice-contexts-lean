module

public import CharacterizationsChecks.Concepts

/-!
# Infomorphism composition and concept-context maps

Category laws are written directly for the typed morphism structure. This development does not
import Mathlib's category-theory interface. The one-sided universal properties are explicit
existence-and-uniqueness statements, not assumptions of an abstract adjunction.
-/

@[expose] public section

universe u v w x y z

namespace CharacterizationsChecks

open Lean.Order Lean.Order.PartialOrder

variable {X : Type u} {U : Type v} {Y : Type w} {V : Type x} {Z : Type y} {W : Type z}
variable [CompleteLattice X] [CompleteLattice U] [CompleteLattice Y] [CompleteLattice V]
variable [CompleteLattice Z] [CompleteLattice W]

namespace Context

/-- Every antitone Galois connection gives exactly a Galois ideal. -/
def ofGalois (F : X → U) (G : U → X) (h : ∀ a t, t ⊑ F a ↔ a ⊑ G t) : Context X U where
  incidence a t := a ⊑ G t
  lower_left hab hb := rel_trans hab hb
  lower_right {a} {s} {t} hst ha := (h a s).mp (rel_trans hst ((h a t).mpr ha))
  join_left S _ hs := sup_le S hs
  join_right a S hs := (h a (Sup S)).mp (sup_le S (fun t ht ↦ (h a t).mpr (hs t ht)))

theorem ofGalois_F (F : X → U) (G : U → X) (h : ∀ a t, t ⊑ F a ↔ a ⊑ G t) (a : X) :
    (ofGalois F G h).F a = F a :=
  (sup_congr (fun t ↦ (h a t).symm)).trans (sup_principal (F a))

theorem ofGalois_G (F : X → U) (G : U → X) (h : ∀ a t, t ⊑ F a ↔ a ⊑ G t) (t : U) :
    (ofGalois F G h).G t = G t := sup_principal (G t)

noncomputable def concept (I : Context X U) : Context I.Extent I.Intent :=
  ofGalois (fun a ↦ ⟨I.F a.val, I.FGF a.val⟩) (fun t ↦ ⟨I.G t.val, I.GFG t.val⟩)
    (fun a t ↦ (I.incidence_iff_le_F a.val t.val).symm.trans
      (I.incidence_iff_le_G a.val t.val))

theorem concept_incidence_iff (I : Context X U) (a : I.Extent) (t : I.Intent) :
    I.concept.incidence a t ↔ I.incidence a.val t.val :=
  (I.incidence_iff_le_G a.val t.val).symm

noncomputable def closeExtent (I : Context X U) (a : X) : I.Extent :=
  ⟨I.c a, I.c_closure.idem a⟩

noncomputable def closeIntent (I : Context X U) (t : U) : I.Intent :=
  ⟨I.d t, I.d_closure.idem t⟩

theorem closeExtent_closed (I : Context X U) (a : I.Extent) : I.closeExtent a.val = a :=
  Subtype.ext a.property

theorem closeIntent_closed (I : Context X U) (t : I.Intent) : I.closeIntent t.val = t :=
  Subtype.ext t.property

end Context

/-- Typed infomorphisms, including their incidence-law proof. -/
structure Hom (I : Context X U) (J : Context Y V) where
  obj : X → Y
  attr : V → U
  law : IsInfomorphism I J obj attr

namespace Hom

variable {I : Context X U} {J : Context Y V} {K : Context Z W}

theorem ext {a b : Hom I J} (hf : a.obj = b.obj) (hg : a.attr = b.attr) : a = b := by
  cases a
  cases b
  cases hf
  cases hg
  rfl

def id (I : Context X U) : Hom I I := ⟨fun a ↦ a, fun t ↦ t, fun _ _ ↦ Iff.rfl⟩

def comp (b : Hom J K) (a : Hom I J) : Hom I K :=
  ⟨fun x ↦ b.obj (a.obj x), fun t ↦ a.attr (b.attr t),
    fun x t ↦ (a.law x (b.attr t)).trans (b.law (a.obj x) t)⟩

theorem id_comp (a : Hom I J) : comp (id J) a = a := ext rfl rfl
theorem comp_id (a : Hom I J) : comp a (id I) = a := ext rfl rfl

theorem assoc {T : Type u} {S : Type v} [CompleteLattice T] [CompleteLattice S]
    {H : Context T S} (a : Hom I J) (b : Hom J K) (c : Hom K H) :
    comp c (comp b a) = comp (comp c b) a := ext rfl rfl

/-- The concept-context construction on morphisms. -/
noncomputable def map (a : Hom I J) : Hom I.concept J.concept where
  obj x := J.closeExtent (a.obj x.val)
  attr t := I.closeIntent (a.attr t.val)
  law x t := (I.concept_incidence_iff x (I.closeIntent (a.attr t.val))).trans
    ((CharacterizationsChecks.concept_incidence a.law x t).trans
      (J.concept_incidence_iff (J.closeExtent (a.obj x.val)) t).symm)

theorem map_id (I : Context X U) : map (id I) = id I.concept := by
  apply ext
  · exact funext (fun a ↦ I.closeExtent_closed a)
  · exact funext (fun t ↦ I.closeIntent_closed t)

theorem map_comp (a : Hom I J) (b : Hom J K) : map (comp b a) = comp (map b) (map a) := by
  apply ext
  · apply funext
    intro x
    exact Subtype.ext (normalized_invariant b.law (a.obj x.val)).symm
  · apply funext
    intro t
    exact Subtype.ext (normalized_invariant
      ((transpose_infomorphism I J a.obj a.attr).mp a.law) (b.attr t.val)).symm

/-- Lifts of arbitrary morphisms between concept contexts (Proposition 4.8). -/
noncomputable def lift (a : Hom I.concept J.concept) : Hom I J where
  obj x := (a.obj (I.closeExtent x)).val
  attr t := (a.attr (J.closeIntent t)).val
  law x t := (I.close_left x _).symm.trans
    ((I.concept_incidence_iff _ _).symm.trans
      ((a.law (I.closeExtent x) (J.closeIntent t)).trans
        ((J.concept_incidence_iff _ _).trans (J.close_right _ t))))

theorem map_lift (a : Hom I.concept J.concept) : map (lift a) = a := by
  apply ext
  · apply funext
    intro x
    change J.closeExtent (a.obj (I.closeExtent x.val)).val = a.obj x
    rw [I.closeExtent_closed]
    exact J.closeExtent_closed _
  · apply funext
    intro t
    change I.closeIntent (a.attr (J.closeIntent t.val)).val = a.attr t
    rw [J.closeIntent_closed]
    exact I.closeIntent_closed _

/-- The kernel relation uses every ambient input, exactly as in the manuscript. -/
def Equivalent (a b : Hom I J) : Prop :=
  (∀ x, J.c (a.obj x) = J.c (b.obj x)) ∧ (∀ t, I.d (a.attr t) = I.d (b.attr t))

theorem equivalent_iff_map_eq (a b : Hom I J) : Equivalent a b ↔ map a = map b := by
  constructor
  · intro ⟨hf, hg⟩
    exact ext (funext (fun x ↦ Subtype.ext (hf x.val)))
      (funext (fun t ↦ Subtype.ext (hg t.val)))
  · intro h
    constructor
    · intro x
      have he := congrArg (fun m : Hom I.concept J.concept ↦ (m.obj (I.closeExtent x)).val) h
      exact (normalized_invariant a.law x).symm.trans (he.trans (normalized_invariant b.law x))
    · intro t
      have he := congrArg (fun m : Hom I.concept J.concept ↦ (m.attr (J.closeIntent t)).val) h
      have ha := normalized_invariant
        ((transpose_infomorphism I J a.obj a.attr).mp a.law) t
      have hb := normalized_invariant
        ((transpose_infomorphism I J b.obj b.attr).mp b.law) t
      exact ha.symm.trans (he.trans hb)

theorem equivalent_comp {a a' : Hom I J} {b b' : Hom J K}
    (ha : Equivalent a a') (hb : Equivalent b b') : Equivalent (comp b a) (comp b' a') := by
  apply (equivalent_iff_map_eq _ _).mpr
  rw [map_comp, map_comp, (equivalent_iff_map_eq _ _).mp ha, (equivalent_iff_map_eq _ _).mp hb]

/-- Retraction maps of Theorem 4.13, before passing to the quotient. -/
noncomputable def retract (I : Context X U) : Hom I I.concept where
  obj := I.closeExtent
  attr t := t.val
  law a t := (I.close_left a t.val).symm.trans
    (I.concept_incidence_iff (I.closeExtent a) t).symm

noncomputable def sectionMap (I : Context X U) : Hom I.concept I where
  obj a := a.val
  attr := I.closeIntent
  law a t := (I.concept_incidence_iff _ _).trans (I.close_right a.val t)

theorem retract_section (I : Context X U) : comp (retract I) (sectionMap I) = id I.concept := by
  exact ext (funext I.closeExtent_closed) (funext I.closeIntent_closed)

theorem section_retract_equivalent (I : Context X U) :
    Equivalent (comp (sectionMap I) (retract I)) (id I) :=
  ⟨I.c_closure.idem, I.d_closure.idem⟩

/-- Proposition 4.10, first universal property: unique factor through the stated unit. -/
theorem one_sided_reflection (hc : ∀ a, J.c a = a) (hd : ∀ t, I.d t = t)
    (a : Hom I J) :
    ∃ b : Hom I.concept J, comp b (retract I) = a ∧
      ∀ b' : Hom I.concept J, comp b' (retract I) = a → b' = b := by
  let b : Hom I.concept J := {
    obj := fun x ↦ a.obj x.val
    attr := fun t ↦ ⟨a.attr t, hd _⟩
    law := fun x t ↦ (I.concept_incidence_iff _ _).trans (a.law x.val t) }
  have factor : comp b (retract I) = a := by
    apply ext
    · apply funext
      intro x
      have he := normalized_invariant a.law x
      rw [hc, hc] at he
      exact he
    · rfl
  refine ⟨b, factor, ?_⟩
  intro b' hb
  apply ext
  · apply funext
    intro x
    have he := congrArg (fun m : Hom I J ↦ m.obj x.val) hb
    change b'.obj (I.closeExtent x.val) = a.obj x.val at he
    rw [I.closeExtent_closed] at he
    exact he
  · apply funext
    intro t
    exact Subtype.ext (congrArg (fun m : Hom I J ↦ m.attr t) hb)

/-- Proposition 4.10, dual universal property: unique factor through the stated counit. -/
theorem one_sided_coreflection (hd : ∀ t, I.d t = t) (hc : ∀ a, J.c a = a)
    (a : Hom I J) :
    ∃ b : Hom I J.concept, comp (sectionMap J) b = a ∧
      ∀ b' : Hom I J.concept, comp (sectionMap J) b' = a → b' = b := by
  let b : Hom I J.concept := {
    obj := fun x ↦ ⟨a.obj x, hc _⟩
    attr := fun t ↦ a.attr t.val
    law := fun x t ↦ (a.law x t.val).trans
      (J.concept_incidence_iff ⟨a.obj x, hc _⟩ t).symm }
  have factor : comp (sectionMap J) b = a := by
    apply ext
    · rfl
    · apply funext
      intro t
      have he := normalized_invariant
        ((transpose_infomorphism I J a.obj a.attr).mp a.law) t
      change I.d (a.attr (J.d t)) = I.d (a.attr t) at he
      rw [hd, hd] at he
      exact he
  refine ⟨b, factor, ?_⟩
  intro b' hb
  apply ext
  · apply funext
    intro x
    exact Subtype.ext (congrArg (fun m : Hom I J ↦ m.obj x) hb)
  · apply funext
    intro t
    have he := congrArg (fun m : Hom I J ↦ m.attr t.val) hb
    change b'.attr (J.closeIntent t.val) = a.attr t.val at he
    rw [J.closeIntent_closed] at he
    exact he

end Hom

end CharacterizationsChecks
