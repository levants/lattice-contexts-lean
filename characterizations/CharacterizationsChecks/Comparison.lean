module

public import CharacterizationsChecks.Powersets

/-!
# Underlying binary Chu morphisms

The chosen arrow convention agrees with the manuscript. Full faithfulness here imposes no
monotonicity or join-preservation condition on components. The objects in the lattice-theoretic
image must still satisfy the Galois-ideal hypotheses; arbitrary Chu incidences need not do so.
-/

@[expose] public section

universe u v w x y z

namespace CharacterizationsChecks

open Lean.Order

structure RelationHom {X : Type u} {U : Type v} {Y : Type w} {V : Type x}
    (I : X → U → Prop) (J : Y → V → Prop) where
  obj : X → Y
  attr : V → U
  law : ∀ a t, I a (attr t) ↔ J (obj a) t

namespace RelationHom

def id {X : Type u} {U : Type v} (I : X → U → Prop) : RelationHom I I :=
  ⟨fun a ↦ a, fun t ↦ t, fun _ _ ↦ Iff.rfl⟩

def comp {X : Type u} {U : Type v} {Y : Type w} {V : Type x} {Z : Type y} {W : Type z}
    {I : X → U → Prop} {J : Y → V → Prop} {K : Z → W → Prop}
    (b : RelationHom J K) (a : RelationHom I J) : RelationHom I K :=
  ⟨fun x ↦ b.obj (a.obj x), fun t ↦ a.attr (b.attr t),
    fun x t ↦ (a.law x (b.attr t)).trans (b.law (a.obj x) t)⟩

end RelationHom

variable {X : Type u} {U : Type v} {Y : Type w} {V : Type x} {Z : Type y} {W : Type z}
variable [CompleteLattice X] [CompleteLattice U] [CompleteLattice Y] [CompleteLattice V]
variable [CompleteLattice Z] [CompleteLattice W]
variable {I : Context X U} {J : Context Y V} {K : Context Z W}

def forgetHom (a : Hom I J) : RelationHom I.incidence J.incidence := ⟨a.obj, a.attr, a.law⟩
def restoreHom (a : RelationHom I.incidence J.incidence) : Hom I J := ⟨a.obj, a.attr, a.law⟩

theorem restore_forget (a : Hom I J) : restoreHom (forgetHom a) = a := rfl
theorem forget_restore (a : RelationHom I.incidence J.incidence) :
    forgetHom (restoreHom a) = a := rfl

theorem forget_id (I : Context X U) : forgetHom (Hom.id I) = RelationHom.id I.incidence := rfl
theorem forget_comp (a : Hom I J) (b : Hom J K) :
    forgetHom (Hom.comp b a) = RelationHom.comp (forgetHom b) (forgetHom a) := rfl

/-- The full and faithful assertion is an inverse pair of maps on each hom-set. -/
theorem chu_hom_bijection :
    (∀ a : Hom I J, restoreHom (forgetHom a) = a) ∧
      (∀ a : RelationHom I.incidence J.incidence, forgetHom (restoreHom a) = a) :=
  ⟨restore_forget, forget_restore⟩

end CharacterizationsChecks
