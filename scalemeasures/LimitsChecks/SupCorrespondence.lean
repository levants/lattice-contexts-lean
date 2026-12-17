module

public import LimitsChecks.Compatibility

/-!
# Closed-extent maps

This checks the hom-set correspondence in the actual context coordinates. The abstract
category-theoretic packaging of an equivalence is not part of this dependency-free project.
-/

@[expose] public section
universe u v w x
namespace LimitsChecks
open CharacterizationsChecks BondChecks Lean.Order Lean.Order.PartialOrder
open Lean.Order.CompleteLattice

variable {X : Type u} {U : Type v} {Y : Type w} {V : Type x}
variable [CompleteLattice X] [CompleteLattice U] [CompleteLattice Y] [CompleteLattice V]
variable (I : Context X U) (J : Context Y V)

noncomputable instance extentLattice (I : Context X U) : CompleteLattice (Closed I.c) :=
  closedCompleteLattice I.c_closure

noncomputable def bondLeft (R : Bond I J) (a : Closed I.c) : Closed J.c :=
  ⟨J.G (R.rel.F a.val), J.GFG _⟩

noncomputable def bondRight (R : Bond I J) (b : Closed J.c) : Closed I.c :=
  ⟨R.rel.G (J.F b.val), R.col_closed _⟩

theorem bond_adjunction (R : Bond I J) : Adjunction (bondLeft I J R) (bondRight I J R) := by
  intro a b
  change J.G (R.rel.F a.val) ⊑ b.val ↔ a.val ⊑ R.rel.G (J.F b.val)
  rw [← R.rel.incidence_iff_le_G, R.rel.incidence_iff_le_F]
  constructor
  · intro h
    have he := J.F_antitone h
    change J.F b.val ⊑ J.d (R.rel.F a.val) at he
    rw [R.row_closed] at he
    exact he
  · intro h
    have he := J.G_antitone h
    change J.G (R.rel.F a.val) ⊑ J.c b.val at he
    rw [b.property] at he
    exact he

theorem bondLeft_joins (R : Bond I J) : PreservesJoins (bondLeft I J R) :=
  adjunction_preservesJoins (bond_adjunction I J R)

theorem bondLeft_id (a : Closed I.c) : bondLeft I I (Bond.id I) a = a :=
  Subtype.ext a.property

theorem bondLeft_comp {Z W : Type u} [CompleteLattice Z] [CompleteLattice W]
    (K : Context Z W) (R : Bond I J) (Q : Bond J K) (a : Closed I.c) :
    bondLeft I K (Bond.comp Q R) a = bondLeft J K Q (bondLeft I J R a) := by
  apply Subtype.ext
  change K.G ((Bond.comp Q R).rel.F a.val) = _
  rw [Bond.comp_F]
  rfl

noncomputable def closeObject (a : X) : Closed I.c := ⟨I.c a, I.c_closure.idem a⟩
noncomputable def closeColumn (t : V) : Closed J.c := ⟨J.G t, J.GFG t⟩

/-- The inverse construction uses the residual proved to be a right adjoint. -/
noncomputable def bondOfSup (h : Closed I.c → Closed J.c) (hh : PreservesJoins h) : Bond I J :=
  Bond.ofGalois (fun a ↦ J.F (h (closeObject I a)).val)
    (fun t ↦ (residual h (closeColumn J t)).val)
    (fun a t ↦ by
      rw [← J.incidence_iff_le_F, J.incidence_iff_le_G]
      change h (closeObject I a) ⊑ closeColumn J t ↔ _
      rw [preservesJoins_adjunction hh]
      exact I.c_closure.le_closed_iff (residual h (closeColumn J t)).property)
    (fun a ↦ J.FGF _) (fun t ↦ (residual h (closeColumn J t)).property)

theorem bondOfSup_F (h : Closed I.c → Closed J.c) (hh : PreservesJoins h) (a : X) :
    (bondOfSup I J h hh).rel.F a = J.F (h (closeObject I a)).val := Bond.ofGalois_F ..

theorem bondOfSup_G (h : Closed I.c → Closed J.c) (hh : PreservesJoins h) (t : V) :
    (bondOfSup I J h hh).rel.G t = (residual h (closeColumn J t)).val := Bond.ofGalois_G ..

theorem sup_roundtrip (h : Closed I.c → Closed J.c) (hh : PreservesJoins h) :
    bondLeft I J (bondOfSup I J h hh) = h := by
  apply funext
  intro a
  apply Subtype.ext
  change J.G ((bondOfSup I J h hh).rel.F a.val) = (h a).val
  rw [bondOfSup_F]
  have ha : closeObject I a.val = a := Subtype.ext a.property
  rw [ha]
  exact (h a).property

theorem bond_roundtrip (R : Bond I J) :
    bondOfSup I J (bondLeft I J R) (bondLeft_joins I J R) = R := by
  apply Bond.ext
  intro a t
  rw [(bondOfSup I J _ _).rel.incidence_iff_le_F, bondOfSup_F]
  change t ⊑ J.d (R.rel.F (I.c a)) ↔ R.rel.incidence a t
  rw [R.F_absorb, R.row_closed, R.rel.incidence_iff_le_F]

/-- Join-closed carriers from the two equalizer descriptions coincide. -/
theorem equalizer_carriers (R Q : Bond I J) (a : Closed I.c) :
    bondLeft I J R a = bondLeft I J Q a ↔ (equalizerCarrier R Q).mem a.val := by
  constructor
  · intro h
    refine ⟨a.property, ?_⟩
    have he := congrArg (fun b ↦ J.F b.val) h
    change J.d (R.rel.F a.val) = J.d (Q.rel.F a.val) at he
    rw [R.row_closed, Q.row_closed] at he
    exact he
  · intro h
    apply Subtype.ext
    exact congrArg J.G h.2

end LimitsChecks
