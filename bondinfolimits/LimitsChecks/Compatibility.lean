module

public import LimitsChecks.Functional

/-!
# Dual universal properties and normalization compatibility

The displayed two-line calculation is checked for arbitrary index types, including the
empty type. Equality of raw contravariant components is neither assumed nor claimed.
-/

@[expose] public section
universe u v w x y
namespace LimitsChecks
open CharacterizationsChecks BondChecks Lean.Order Lean.Order.PartialOrder
open Lean.Order.CompleteLattice

variable {T : Type u} {X : T → Type v} {U : T → Type w}
variable [∀ t, CompleteLattice (X t)] [∀ t, CompleteLattice (U t)]
variable {A : Type x} {B : Type y} [CompleteLattice A] [CompleteLattice B]

theorem evaluation_joins (t : T) : PreservesJoins (fun a : ∀ t, X t ↦ a t) :=
  fun S ↦ sup_apply S t

/-- Both mediator components preserve arbitrary joins under the stated hypotheses. -/
theorem combinedInfo_joins (I : Context A B) (J : ∀ t, Context (X t) (U t))
    (a : ∀ t, Info I (J t)) (hf : ∀ t, PreservesJoins (a t).obj)
    (hg : ∀ t, PreservesJoins (a t).attr) :
    PreservesJoins (combinedInfo I J a).obj ∧ PreservesJoins (combinedInfo I J a).attr :=
  ⟨coordinateMap_joins _ hf, combinedMap_joins _ hg⟩

/-- Actual join-preserving product mediator and uniqueness among join-preserving pairs. -/
theorem functional_product (I : Context A B) (J : ∀ t, Context (X t) (U t))
    (a : ∀ t, Info I (J t)) (hf : ∀ t, PreservesJoins (a t).obj)
    (hg : ∀ t, PreservesJoins (a t).attr) :
    ∃ P : Info I (coordinate J),
      (PreservesJoins P.obj ∧ PreservesJoins P.attr) ∧
      (∀ t, Info.comp (functionalProjection J t) P = a t) ∧
      ∀ Q, PreservesJoins Q.attr →
        (∀ t, Info.comp (functionalProjection J t) Q = a t) → Q = P :=
  ⟨combinedInfo I J a, combinedInfo_joins I J a hf hg,
    functional_factorization I J a hg, fun Q hQ ↦ functional_unique I J a Q hQ⟩

/-- Cartesian incidence is preserved by swapping carriers and transposing each factor. -/
theorem coordinate_transpose (J : ∀ t, Context (X t) (U t)) :
    coordinate (fun t ↦ (J t).transpose) = (coordinate J).transpose := rfl

noncomputable def coprojectionBond (J : ∀ t, Context (X t) (U t)) (t : T) :
    Bond (J t) (coordinate J) := (projectionBond (fun s ↦ (J s).transpose) t).transpose

noncomputable def coproductBond (J : ∀ t, Context (X t) (U t)) (K : Context A B)
    (R : ∀ t, Bond (J t) K) : Bond (coordinate J) K :=
  (productBond K.transpose (fun t ↦ (J t).transpose) (fun t ↦ (R t).transpose)).transpose

theorem coproduct_factorization (J : ∀ t, Context (X t) (U t)) (K : Context A B)
    (R : ∀ t, Bond (J t) K) (t : T) :
    Bond.comp (coproductBond J K R) (coprojectionBond J t) = R t := by
  have h := congrArg Bond.transpose
    (product_factorization K.transpose (fun s ↦ (J s).transpose) (fun s ↦ (R s).transpose) t)
  rw [Bond.transpose_comp] at h
  exact h

theorem coproduct_unique (J : ∀ t, Context (X t) (U t)) (K : Context A B)
    (R : ∀ t, Bond (J t) K) (Q : Bond (coordinate J) K)
    (h : ∀ t, Bond.comp Q (coprojectionBond J t) = R t) : Q = coproductBond J K R := by
  have ht (t : T) := congrArg Bond.transpose (h t)
  simp only [Bond.transpose_comp] at ht
  exact congrArg Bond.transpose
    (product_unique K.transpose (fun t ↦ (J t).transpose) (fun t ↦ (R t).transpose)
      Q.transpose ht)

theorem bond_coproduct (J : ∀ t, Context (X t) (U t)) (K : Context A B)
    (R : ∀ t, Bond (J t) K) :
    ∃ P : Bond (coordinate J) K, (∀ t, Bond.comp P (coprojectionBond J t) = R t) ∧
      ∀ Q, (∀ t, Bond.comp Q (coprojectionBond J t) = R t) → Q = P :=
  ⟨coproductBond J K R, coproduct_factorization J K R, coproduct_unique J K R⟩

noncomputable def functionalCoprojection (J : ∀ t, Context (X t) (U t)) (t : T) :
    Info (J t) (coordinate J) := (functionalProjection (fun s ↦ (J s).transpose) t).transpose

noncomputable def combinedCoInfo (J : ∀ t, Context (X t) (U t)) (K : Context A B)
    (a : ∀ t, Info (J t) K) : Info (coordinate J) K :=
  (combinedInfo K.transpose (fun t ↦ (J t).transpose) (fun t ↦ (a t).transpose)).transpose

theorem functional_coproduct_factorization (J : ∀ t, Context (X t) (U t)) (K : Context A B)
    (a : ∀ t, Info (J t) K) (hf : ∀ t, PreservesJoins (a t).obj) (t : T) :
    Info.comp (combinedCoInfo J K a) (functionalCoprojection J t) = a t :=
  congrArg Info.transpose
    (functional_factorization K.transpose (fun s ↦ (J s).transpose) (fun s ↦ (a s).transpose)
      hf t)

theorem functional_coproduct_unique (J : ∀ t, Context (X t) (U t)) (K : Context A B)
    (a : ∀ t, Info (J t) K) (b : Info (coordinate J) K) (hf : PreservesJoins b.obj)
    (h : ∀ t, Info.comp b (functionalCoprojection J t) = a t) : b = combinedCoInfo J K a :=
  congrArg Info.transpose
    (functional_unique K.transpose (fun t ↦ (J t).transpose) (fun t ↦ (a t).transpose)
      b.transpose hf (fun t ↦ congrArg Info.transpose (h t)))

theorem functional_projection_joins (J : ∀ t, Context (X t) (U t)) (t : T) :
    PreservesJoins (functionalProjection J t).obj ∧
      PreservesJoins (functionalProjection J t).attr :=
  ⟨evaluation_joins t, insert_joins t⟩

theorem functional_coprojection_joins (J : ∀ t, Context (X t) (U t)) (t : T) :
    PreservesJoins (functionalCoprojection J t).obj ∧
      PreservesJoins (functionalCoprojection J t).attr :=
  ⟨insert_joins t, evaluation_joins t⟩

theorem functional_coproduct (J : ∀ t, Context (X t) (U t)) (K : Context A B)
    (a : ∀ t, Info (J t) K) (hf : ∀ t, PreservesJoins (a t).obj)
    (hg : ∀ t, PreservesJoins (a t).attr) :
    ∃ P : Info (coordinate J) K,
      (PreservesJoins P.obj ∧ PreservesJoins P.attr) ∧
      (∀ t, Info.comp P (functionalCoprojection J t) = a t) ∧
      ∀ Q, PreservesJoins Q.obj →
        (∀ t, Info.comp Q (functionalCoprojection J t) = a t) → Q = P := by
  have hj := combinedInfo_joins K.transpose (fun t ↦ (J t).transpose)
    (fun t ↦ (a t).transpose) hg hf
  exact ⟨combinedCoInfo J K a, ⟨hj.2, hj.1⟩,
    functional_coproduct_factorization J K a hf,
    fun Q hQ ↦ functional_coproduct_unique J K a Q hQ⟩

/-- Canonical object components combine exactly. -/
theorem canonical_product_obj (I : Context A B) (J : ∀ t, Context (X t) (U t))
    (R : ∀ t, Bond I (J t)) (a : A) :
    (productBond I J R).representative.obj a = fun t ↦ (R t).representative.obj a := by
  change (coordinate J).G ((synchronized (fun t ↦ (R t).rel)).F a) = _
  rw [synchronized_F, coordinate_G]
  rfl

/-- `G` sends the join of canonical attributes to the meet of closed columns. -/
theorem normalized_attribute_join (I : Context A B) (f : T → A)
    (hf : ∀ t, I.c (f t) = f t) :
    I.G (iSup (fun t ↦ I.F (f t))) = iInf f := by
  rw [G_iSup]
  exact iInf_congr hf

/-- The compressed display, followed by the exact attribute normalization equality. -/
theorem canonical_product_attr (I : Context A B) (J : ∀ t, Context (X t) (U t))
    (R : ∀ t, Bond I (J t)) (b : ∀ t, U t) :
    I.G ((productBond I J R).representative.attr b) =
        iInf (fun t ↦ (R t).rel.G (b t)) ∧
      I.G ((combinedInfo I J (fun t ↦ (R t).representative)).attr b) =
        iInf (fun t ↦ (R t).rel.G (b t)) ∧
      I.d ((combinedInfo I J (fun t ↦ (R t).representative)).attr b) =
        (productBond I J R).representative.attr b := by
  have hc := closed_iInf I.c_closure (fun t ↦ (R t).rel.G (b t))
    (fun t ↦ (R t).col_closed (b t))
  have hj := normalized_attribute_join I (fun t ↦ (R t).rel.G (b t))
    (fun t ↦ (R t).col_closed (b t))
  have hp : (productBond I J R).representative.attr b =
      I.F (iInf (fun t ↦ (R t).rel.G (b t))) := by
    change I.F ((synchronized (fun t ↦ (R t).rel)).G b) = _
    rw [synchronized_G]
  refine ⟨?_, hj, ?_⟩
  · rw [hp]
    exact hc
  · change I.F (I.G (iSup (fun t ↦ I.F ((R t).rel.G (b t))))) = _
    rw [hj, hp]

/-- The raw combined representative induces precisely the synchronized product bond. -/
theorem product_induced (I : Context A B) (J : ∀ t, Context (X t) (U t))
    (a : ∀ t, Info I (J t)) :
    (combinedInfo I J a).induced = productBond I J (fun t ↦ (a t).induced) := by
  apply Bond.ext
  intro x b
  rw [Info.induced_incidence]
  change (∀ t, (J t).incidence ((a t).obj x) (b t)) ↔
    ∀ t, (a t).induced.rel.incidence x (b t)
  exact ⟨fun h t ↦ ((a t).induced_incidence x (b t)).mpr (h t),
    fun h t ↦ ((a t).induced_incidence x (b t)).mp (h t)⟩

theorem canonical_product_same_bond (I : Context A B) (J : ∀ t, Context (X t) (U t))
    (R : ∀ t, Bond I (J t)) :
    (combinedInfo I J (fun t ↦ (R t).representative)).induced = productBond I J R := by
  rw [product_induced]
  exact congrArg (productBond I J) (funext (fun t ↦ (R t).induced_representative))

end LimitsChecks
