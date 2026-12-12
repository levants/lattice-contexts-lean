module

public import CharacterizationsChecks.Powersets

/-!
# Sections as companions and the diamond obstruction

For a join map p : U → V, use the common object lattice Vᵒᵖ. The columns at u and v
coincide exactly when p u = v. In Example 3.20 the five closed subsets of a three-point
set form the diamond. Its three atoms have forced lifts, incompatible with binary joins.
-/

@[expose] public section

namespace CharacterizationsChecks.Diamond

open Lean.Order Lean.Order.PartialOrder
open scoped Std.Internal.Order

universe u v

variable {U : Type u} {V : Type v} [CompleteLattice U] [CompleteLattice V]

/-- Source incidence at x and u means p u ≤ x in the original order of V. -/
noncomputable def source (p : U → V) (hp : PreservesJoins p) : Context (Dual V) U :=
  Context.ofGalois (fun x ↦ residual p x.val) (fun u ↦ ⟨p u⟩)
    (fun x u ↦ (preservesJoins_adjunction hp u x.val).symm)

/-- Target incidence at x and v means v ≤ x. -/
noncomputable def target (V : Type v) [CompleteLattice V] : Context (Dual V) V :=
  Context.ofGalois Dual.val Dual.mk (fun _ _ ↦ Iff.rfl)

/-- The backward components over the identity are precisely the sections of p. -/
theorem companion_iff_section (p : U → V) (hp : PreservesJoins p) (g : V → U) :
    IsInfomorphism (source p hp) (target V) id g ↔ ∀ v, p (g v) = v := by
  change (∀ x : Dual V, ∀ v, p (g v) ⊑ x.val ↔ v ⊑ x.val) ↔ _
  constructor
  · intro h v
    exact rel_antisymm ((h ⟨v⟩ v).mpr rel_refl) ((h ⟨p (g v)⟩ v).mp rel_refl)
  · intro h x v
    rw [h v]

/-- The prescribed object map preserves all joins. -/
theorem identity_joins (V : Type v) [CompleteLattice V] :
    PreservesJoins (id : Dual V → Dual V) :=
  adjunction_preservesJoins (h := id) (fun _ _ ↦ Iff.rfl)

/-- The ground set of three points. -/
abbrev E := Fin 3

/-- A subset spans the top when it contains two distinct points. -/
def multiple (S : E → Prop) : Prop := ∃ i j, S i ∧ S j ∧ i ≠ j

/-- The closure fixes empty and singleton sets and fills in every pair. -/
def hull (S : E → Prop) (i : E) : Prop := S i ∨ multiple S

/-- The three closure laws for the diamond presentation. -/
theorem hull_laws : Closure hull where
  extensive _ _ h := Or.inl h
  mono _ _ h _ := by
    rintro (hi | ⟨a, b, ha, hb, hab⟩)
    · exact Or.inl (h _ hi)
    · exact Or.inr ⟨a, b, h _ ha, h _ hb, hab⟩
  idem S := by
    apply rel_antisymm
    · intro i hi
      rcases hi with hi | ⟨a, b, ha, hb, hab⟩
      · exact hi
      · right
        rcases ha with ha | h
        · rcases hb with hb | h
          · exact ⟨a, b, ha, hb, hab⟩
          · exact h
        · exact h
    · exact fun _ h ↦ Or.inl h

/-- The five fixed points ordered by inclusion. -/
abbrev M := Closed hull

noncomputable scoped instance diamondLattice : CompleteLattice M := closedCompleteLattice hull_laws

/-- The quotient from the powerset onto the diamond. -/
def project (S : E → Prop) : M := ⟨hull S, hull_laws.idem S⟩

/-- Closing a set preserves joins into the fixed-point lattice. -/
theorem project_joins : PreservesJoins project :=
  adjunction_preservesJoins (h := fun D : M ↦ D.val)
    (fun _ D ↦ hull_laws.le_closed_iff D.property)

/-- Inclusion of the closed subsets is one companion. -/
theorem inclusion_companion :
    IsInfomorphism (source project project_joins) (target M) id (fun D ↦ D.val) :=
  (companion_iff_section _ _ _).mpr (fun D ↦ Subtype.ext D.property)

/-- A singleton, viewed as a closed subset. -/
def atom (i : E) : M :=
  ⟨fun x ↦ x = i, by
    funext x
    apply propext
    exact ⟨fun h ↦ h.elim id (fun ⟨_, _, ha, hb, hne⟩ ↦
      False.elim (hne (ha.trans hb.symm))), Or.inl⟩⟩

/-- The greatest closed subset. -/
def whole : M := ⟨fun _ ↦ True, by funext i; exact propext ⟨fun _ ↦ trivial, Or.inl⟩⟩

/-- Every proper closed subset has exactly one inverse image. -/
theorem forced {S : E → Prop} {D : M} (h : project S = D) (hd : D ≠ whole) : S = D.val := by
  subst D
  have small : ¬ multiple S := by
    intro hm
    exact hd (Subtype.ext (funext fun _ ↦ propext ⟨fun _ ↦ trivial, fun _ ↦ Or.inr hm⟩))
  exact funext fun _ ↦ propext ⟨Or.inl, fun h ↦ h.resolve_right small⟩

/-- Exactly the subsets containing a pair map to the top. -/
theorem top_fiber (S : E → Prop) : project S = whole ↔ multiple S := by
  constructor
  · intro h
    have all : ∀ i, hull S i := fun i ↦
      (congrArg (fun D : M ↦ D.val i) h).mpr trivial
    rcases all 0 with h0 | hm
    · rcases all 1 with h1 | hm
      · exact ⟨0, 1, h0, h1, by decide⟩
      · exact hm
    · exact hm
  · exact fun hm ↦ Subtype.ext (funext fun _ ↦ propext ⟨fun _ ↦ trivial, fun _ ↦ Or.inr hm⟩)

/-- The only closed subsets are the empty set, the three singletons, and the top. -/
theorem closed_shape (D : M) :
    D.val = (fun _ ↦ False) ∨ (∃ i, D = atom i) ∨ D = whole := by
  by_cases hm : multiple D.val
  · exact Or.inr (Or.inr ((Subtype.ext D.property : project D.val = D).symm.trans
      ((top_fiber _).mpr hm)))
  by_cases h : ∃ i, D.val i
  · obtain ⟨i, hi⟩ := h
    refine Or.inr (Or.inl ⟨i, Subtype.ext (funext fun j ↦ propext ?_)⟩)
    change D.val j ↔ j = i
    exact ⟨fun hj ↦ Classical.byContradiction (fun ne ↦ hm ⟨j, i, hj, hi, ne⟩),
      fun he ↦ he.symm ▸ hi⟩
  · exact Or.inl (funext fun j ↦ propext ⟨fun hj ↦ h ⟨j, hj⟩, False.elim⟩)

/-- Any subset spanning the top can be chosen there independently. -/
theorem section_with_top (S : E → Prop) (hs : multiple S) :
    ∃ g, IsInfomorphism (source project project_joins) (target M) id g ∧ g whole = S := by
  classical
  let g : M → E → Prop := fun D ↦ if D = whole then S else D.val
  refine ⟨g, (companion_iff_section _ _ _).mpr ?_, ite_eq_left rfl⟩
  intro D
  by_cases h : D = whole
  · subst D
    exact (congrArg project (ite_eq_left rfl : g whole = S)).trans ((top_fiber _).mpr hs)
  · exact (congrArg project (ite_eq_right h : g D = D.val)).trans (Subtype.ext D.property)

/-- Distinct singleton atoms have join equal to the whole set. -/
theorem pair_join (i j : E) (hne : i ≠ j) :
    Sup (fun D ↦ D = atom i ∨ D = atom j) = whole := by
  let S := fun D ↦ D = atom i ∨ D = atom j
  have hi : (Sup S).val i := (show atom i ⊑ Sup S from le_sup S (Or.inl rfl)) i rfl
  have hj : (Sup S).val j := (show atom j ⊑ Sup S from le_sup S (Or.inr rfl)) j rfl
  exact (Subtype.ext (Sup S).property : project (Sup S).val = Sup S).symm.trans
    ((top_fiber _).mpr ⟨i, j, hi, hj, hne⟩)

/-- Every companion sends each singleton to itself. -/
theorem fixes_atom {g : M → E → Prop} (h : IsInfomorphism (source project project_joins)
    (target M) id g) (i : E) : g (atom i) = (atom i).val := by
  apply forced ((companion_iff_section _ _ _).mp h _)
  intro he
  have all : ∀ j : E, j = i := fun j ↦ (congrArg (fun D : M ↦ D.val j) he).mpr trivial
  exact (show (0 : E) ≠ 1 by decide) ((all 0).trans (all 1).symm)

/-- Binary join preservation would force incompatible values at the top. -/
theorem no_binary {g : M → E → Prop} (h : IsInfomorphism (source project project_joins)
    (target M) id g) :
    ¬ ∀ A B : M, g (Sup (fun D ↦ D = A ∨ D = B)) = fun x ↦ g A x ∨ g B x := by
  intro joins
  have ab := joins (atom 0) (atom 1)
  have ac := joins (atom 0) (atom 2)
  rw [pair_join _ _ (by decide), fixes_atom h, fixes_atom h] at ab ac
  have bad := congrFun (ab.symm.trans ac) 1
  exact (show ¬ ((1 : E) = 0 ∨ (1 : E) = 2) by decide) (bad.mp (Or.inr rfl))

/-- In particular no companion preserves arbitrary joins. -/
theorem no_join_companion {g : M → E → Prop} (h : IsInfomorphism (source project project_joins)
    (target M) id g) : ¬ PreservesJoins g := by
  intro hj
  apply no_binary h
  intro A B
  rw [hj]
  funext x
  apply propext
  rw [sup_predicate]
  constructor
  · rintro ⟨_, ⟨D, hD, rfl⟩, hx⟩
    rcases hD with rfl | rfl
    · exact Or.inl hx
    · exact Or.inr hx
  · rintro (ha | hb)
    · exact ⟨_, ⟨A, Or.inl rfl, rfl⟩, ha⟩
    · exact ⟨_, ⟨B, Or.inr rfl, rfl⟩, hb⟩

end CharacterizationsChecks.Diamond
