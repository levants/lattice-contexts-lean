module

public import CharacterizationsChecks.Context

/-!
# Completion and normalized adjunction

Formal counterparts of the residual identities, both completion criteria, the principal-ideal
criterion, and the normalized adjoint criterion in Section 3.2. Component maps are arbitrary.
-/

@[expose] public section

universe u v w x

namespace CharacterizationsChecks

open Lean.Order Lean.Order.PartialOrder

variable {X : Type u} {U : Type v} {Y : Type w} {V : Type x}
variable [CompleteLattice X] [CompleteLattice U] [CompleteLattice Y] [CompleteLattice V]

/-- Proposition 3.3, first identity. -/
theorem residual_G {I : Context X U} {J : Context Y V} {f : X → Y} {g : V → U}
    (h : IsInfomorphism I J f g) (t : V) : residual f (J.G t) = I.G (g t) :=
  residual_principal (fun a ↦ ((isInfomorphism_iff_le I J f g).mp h a t).symm)

/-- Proposition 3.3, second identity, obtained by transposing the contexts. -/
theorem residual_F {I : Context X U} {J : Context Y V} {f : X → Y} {g : V → U}
    (h : IsInfomorphism I J f g) (a : X) : residual g (I.F a) = J.F (f a) :=
  residual_G ((transpose_infomorphism I J f g).mp h) a

noncomputable def companion (I : Context X U) (J : Context Y V) (f : X → Y) (t : V) : U :=
  I.F (residual f (J.G t))

/-- Exactly the three hypotheses in the object-side completion theorem. -/
structure CompletionConditions (I : Context X U) (J : Context Y V) (f : X → Y) : Prop where
  continuous : ∀ a, f (I.c a) ⊑ J.c (f a)
  bound : ∀ t, f (residual f (J.G t)) ⊑ J.G t
  normalized_mono : monotone (fun a ↦ J.c (f a))

theorem completion_necessary {I : Context X U} {J : Context Y V}
    {f : X → Y} {g : V → U} (h : IsInfomorphism I J f g) :
    CompletionConditions I J f where
  continuous := infomorphism_continuous h
  bound t := by
    rw [residual_G h]
    apply (J.incidence_iff_le_G _ _).mp
    exact (h _ _).mp ((I.incidence_iff_le_G _ _).mpr rel_refl)
  normalized_mono := CharacterizationsChecks.normalized_mono h

/-- Sufficiency constructs the companion stated in the manuscript, without monotonicity of f. -/
theorem completion_sufficient {I : Context X U} {J : Context Y V} {f : X → Y}
    (h : CompletionConditions I J f) : IsInfomorphism I J f (companion I J f) := by
  apply (isInfomorphism_iff_le I J f _).mpr
  intro a t
  change a ⊑ I.c (residual f (J.G t)) ↔ f a ⊑ J.G t
  constructor
  · intro ha
    have hb : J.c (f (residual f (J.G t))) ⊑ J.G t :=
      (J.c_closure.le_closed_iff (J.GFG t)).mpr (h.bound t)
    have hd : f (I.c (residual f (J.G t))) ⊑ J.G t :=
      rel_trans (h.continuous _) hb
    have he : J.c (f (I.c (residual f (J.G t)))) ⊑ J.G t :=
      (J.c_closure.le_closed_iff (J.GFG t)).mpr hd
    exact rel_trans (J.le_c (f a)) (rel_trans (h.normalized_mono _ _ ha) he)
  · intro ha
    exact rel_trans (le_residual ha) (I.le_c _)

/-- Theorem 3.4: existence is equivalent to exactly the manuscript's three conditions. -/
theorem object_completion_iff (I : Context X U) (J : Context Y V) (f : X → Y) :
    (∃ g, IsInfomorphism I J f g) ↔ CompletionConditions I J f := by
  exact ⟨fun ⟨_, h⟩ ↦ completion_necessary h,
    fun h ↦ ⟨companion I J f, completion_sufficient h⟩⟩

/-- Theorem 3.9: the dual criterion uses attribute closures and reverses the arrow. -/
theorem attribute_completion_iff (I : Context X U) (J : Context Y V) (g : V → U) :
    (∃ f, IsInfomorphism I J f g) ↔ CompletionConditions J.transpose I.transpose g := by
  constructor
  · intro ⟨f, h⟩
    exact completion_necessary ((transpose_infomorphism I J f g).mp h)
  · intro h
    exact ⟨companion J.transpose I.transpose g,
      (transpose_infomorphism I J _ g).mpr (completion_sufficient h)⟩

/-- The inverse image of each target column is principal with a closed generator. -/
def PrincipalCriterion (I : Context X U) (J : Context Y V) (f : X → Y) : Prop :=
  ∀ t, ∃ b, I.c b = b ∧ ∀ a, f a ⊑ J.G t ↔ a ⊑ b

/-- Corollary 3.6, including the empty-fiber obstruction. -/
theorem principal_completion_iff (I : Context X U) (J : Context Y V) (f : X → Y) :
    (∃ g, IsInfomorphism I J f g) ↔ PrincipalCriterion I J f := by
  constructor
  · intro ⟨g, h⟩ t
    exact ⟨I.G (g t), I.GFG (g t),
      fun a ↦ ((isInfomorphism_iff_le I J f g).mp h a t).symm⟩
  · intro h
    refine ⟨companion I J f, (isInfomorphism_iff_le I J f _).mpr ?_⟩
    intro a t
    obtain ⟨b, hb, he⟩ := h t
    have hr : residual f (J.G t) = b := residual_principal he
    change a ⊑ I.c (residual f (J.G t)) ↔ f a ⊑ J.G t
    rw [hr, hb]
    exact (he a).symm

/-- Proposition 3.11: the residual companion is the normalized given companion. -/
theorem companion_eq_normalization {I : Context X U} {J : Context Y V}
    {f : X → Y} {g : V → U} (h : IsInfomorphism I J f g) (t : V) :
    companion I J f t = I.d (g t) := congrArg I.F (residual_G h t)

theorem normalize_companion {I : Context X U} {J : Context Y V}
    {f : X → Y} {g : V → U} (h : IsInfomorphism I J f g) :
    IsInfomorphism I J f (fun t ↦ I.d (g t)) := by
  intro a t
  exact (I.close_right a (g t)).trans (h a t)

theorem companions_iff_same_normalization {I : Context X U} {J : Context Y V}
    {f : X → Y} {g₀ : V → U} (h₀ : IsInfomorphism I J f g₀) (g : V → U) :
    IsInfomorphism I J f g ↔ ∀ t, I.d (g t) = I.d (g₀ t) := by
  constructor
  · intro h t
    exact (companion_eq_normalization h t).symm.trans (companion_eq_normalization h₀ t)
  · intro h a t
    have he : I.G (g t) = I.G (g₀ t) := by
      calc
        I.G (g t) = I.G (I.d (g t)) := (I.GFG _).symm
        _ = I.G (I.d (g₀ t)) := congrArg I.G (h t)
        _ = I.G (g₀ t) := I.GFG _
    rw [I.incidence_iff_le_G, he]
    exact (I.incidence_iff_le_G _ _).symm.trans (h₀ a t)

/-- Proposition 3.13: monotonicity of the formula does not require completion hypotheses. -/
theorem companion_mono (I : Context X U) (J : Context Y V) (f : X → Y) :
    monotone (companion I J f) := by
  intro t s h
  exact I.F_antitone (residual_mono f _ _ (J.G_antitone h))

/-- Proposition 3.14(i), with the canonical formula and its order preservation. -/
theorem join_completion {I : Context X U} {J : Context Y V} {f : X → Y}
    (hf : PreservesJoins f) (hc : ∀ a, f (I.c a) ⊑ J.c (f a)) :
    IsInfomorphism I J f (companion I J f) ∧ monotone (companion I J f) := by
  refine ⟨completion_sufficient ⟨hc, ?_, ?_⟩, companion_mono I J f⟩
  · intro t
    exact (preservesJoins_adjunction hf _ _).mpr rel_refl
  · intro a b hab
    exact J.c_closure.mono _ _ (preservesJoins_mono hf a b hab)

/-- Proposition 3.14(ii), obtained by actual transposition of the contexts. -/
theorem attribute_join_completion {I : Context X U} {J : Context Y V} {g : V → U}
    (hg : PreservesJoins g) (hc : ∀ t, g (J.d t) ⊑ I.d (g t)) :
    IsInfomorphism I J (companion J.transpose I.transpose g) g ∧
      monotone (companion J.transpose I.transpose g) := by
  have h := join_completion (I := J.transpose) (J := I.transpose) hg hc
  exact ⟨(transpose_infomorphism I J _ g).mpr h.1, h.2⟩

theorem residual_id (a : X) : residual (fun a : X ↦ a) a = a := sup_principal a

theorem identity_object_completion (I : Context X U) (J : Context X V)
    (hc : ∀ a, I.c a ⊑ J.c a) :
    IsInfomorphism I J (fun a ↦ a) (fun t ↦ I.F (J.G t)) := by
  have hj : PreservesJoins (fun a : X ↦ a) :=
    adjunction_preservesJoins (h := fun a : X ↦ a) (fun _ _ ↦ Iff.rfl)
  have hh := (join_completion (I := I) (J := J) hj hc).1
  intro a t
  simpa only [companion, residual_id] using hh a t

theorem identity_attribute_completion (I : Context X U) (J : Context Y U)
    (hd : ∀ t, J.d t ⊑ I.d t) :
    IsInfomorphism I J (fun a ↦ J.G (I.F a)) (fun t ↦ t) :=
  (transpose_infomorphism I J _ _).mpr (identity_object_completion J.transpose I.transpose hd)

/-- Target normalization lands in the actual fixed-point carrier. -/
noncomputable def normalized (J : Context Y V) (f : X → Y) (a : X) : Closed J.c :=
  ⟨J.c (f a), J.c_closure.idem (f a)⟩

omit [CompleteLattice X] in
theorem normalized_le_iff (J : Context Y V) (f : X → Y) (a : X) (b : Closed J.c) :
    normalized J f a ⊑ b ↔ f a ⊑ b.val := J.c_closure.le_closed_iff b.property

/-- For a companion, the right adjoint is the residual of f at closed target values. -/
theorem normalized_adjunction {I : Context X U} {J : Context Y V}
    {f : X → Y} {g : V → U} (h : IsInfomorphism I J f g) :
    Adjunction (normalized J f) (fun b ↦ residual f b.val) := by
  intro a b
  rw [normalized_le_iff]
  change f a ⊑ b.val ↔ a ⊑ residual f b.val
  have hb : J.G (J.F b.val) = b.val := b.property
  have hr : residual f b.val = I.G (g (J.F b.val)) := by
    exact (congrArg (residual f) hb.symm).trans (residual_G h _)
  have he := (isInfomorphism_iff_le I J f g).mp h a (J.F b.val)
  rw [hb] at he
  rw [hr]
  exact he.symm

theorem normalized_right_closed {I : Context X U} {J : Context Y V}
    {f : X → Y} {g : V → U} (h : IsInfomorphism I J f g) (b : Closed J.c) :
    I.c (residual f b.val) = residual f b.val := by
  have hb : J.G (J.F b.val) = b.val := b.property
  rw [← hb, residual_G h]
  exact I.GFG _

/-- Corollary 3.7: joins are taken in the closed target lattice, including its empty join. -/
theorem normalized_join_completion_iff (I : Context X U) (J : Context Y V) (f : X → Y) :
    let _ := closedCompleteLattice J.c_closure
    (∃ g, IsInfomorphism I J f g) ↔
      PreservesJoins (normalized J f) ∧ ∀ a, normalized J f (I.c a) = normalized J f a := by
  let _ := closedCompleteLattice J.c_closure
  constructor
  · intro ⟨g, h⟩
    exact ⟨adjunction_preservesJoins (normalized_adjunction h),
      fun a ↦ Subtype.ext (normalized_invariant h a)⟩
  · intro ⟨hj, hi⟩
    have ha := preservesJoins_adjunction hj
    have hr (b : Closed J.c) : residual (normalized J f) b = residual f b.val :=
      sup_congr (fun a ↦ normalized_le_iff J f a b)
    apply (principal_completion_iff I J f).mpr
    intro t
    let b : Closed J.c := ⟨J.G t, J.GFG t⟩
    have he (a : X) : f a ⊑ b.val ↔ a ⊑ residual f b.val := by
      rw [← normalized_le_iff J f a b, ← hr b]
      exact ha a b
    refine ⟨residual f b.val, ?_, he⟩
    apply rel_antisymm
    · apply (he _).mp
      apply (normalized_le_iff J f _ b).mp
      rw [hi]
      apply (normalized_le_iff J f _ b).mpr
      exact (he _).mpr rel_refl
    · exact I.le_c _

/-- Continuity of the underlying carrier sets for the closures in equation (3.31). -/
def SetClosureContinuous (I : Context X U) (J : Context Y V) (f : X → Y) : Prop :=
  ∀ S a, a ⊑ I.c (Sup S) → f a ⊑ J.c (Sup (image f S))

/-- The set-level continuity comparison, with arbitrary (possibly empty) subsets. -/
theorem set_continuity_completion_iff (I : Context X U) (J : Context Y V) (f : X → Y) :
    (∃ g, IsInfomorphism I J f g) ↔ SetClosureContinuous I J f := by
  constructor
  · intro ⟨g, h⟩ S a ha
    let b : Closed J.c := ⟨J.c (Sup (image f S)), J.c_closure.idem _⟩
    have he (x : X) : f x ⊑ b.val ↔ x ⊑ residual f b.val :=
      (normalized_le_iff J f x b).symm.trans (normalized_adjunction h x b)
    have hs : Sup S ⊑ residual f b.val := by
      apply sup_le
      intro x hx
      apply (he x).mp
      exact rel_trans (le_sup _ ⟨x, hx, rfl⟩) (J.le_c _)
    have hc : I.c (Sup S) ⊑ residual f b.val :=
      (I.c_closure.le_closed_iff (normalized_right_closed h b)).mpr hs
    exact (he a).mpr (rel_trans ha hc)
  · intro h
    apply (principal_completion_iff I J f).mpr
    intro t
    let S := fun a ↦ f a ⊑ J.G t
    let r := residual f (J.G t)
    have hb : J.c (Sup (image f S)) ⊑ J.G t := by
      apply (J.c_closure.le_closed_iff (J.GFG t)).mpr
      exact sup_le _ (fun _ ⟨a, ha, he⟩ ↦ he ▸ ha)
    have hf : f (I.c r) ⊑ J.G t := rel_trans (h S (I.c r) rel_refl) hb
    have hc : I.c r = r := rel_antisymm (le_residual hf) (I.le_c r)
    refine ⟨r, hc, fun a ↦ ⟨le_residual, ?_⟩⟩
    intro ha
    exact rel_trans (h S a (rel_trans ha (I.le_c r))) hb

end CharacterizationsChecks
