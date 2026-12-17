module

public import CharacterizationsChecks.Completion
public import LimitsChecks.SupCorrespondence

/-! # Exact scale measures, Sections 3–5 and the factorization in Section 8 -/
@[expose] public section
namespace ScaleChecks
open CharacterizationsChecks LimitsChecks Lean.Order Lean.Order.PartialOrder
open Lean.Order.CompleteLattice
universe u v w x y z
variable {X : Type u} {U : Type v} {Y : Type w} {V : Type x} {Z : Type y} {W : Type z}
variable [CompleteLattice X] [CompleteLattice U] [CompleteLattice Y] [CompleteLattice V]
variable [CompleteLattice Z] [CompleteLattice W]

/-- The target must be closed. The source argument ranges over the whole lattice. -/
def Scale (I : Context X U) (J : Context Y V) (f : X → Y) : Prop :=
  ∀ b, J.c b = b → I.c (residual f b) = residual f b ∧ ∀ a, f a ⊑ b ↔ a ⊑ residual f b

variable {I : Context X U} {J : Context Y V} {K : Context Z W} {f : X → Y} {g : Y → Z}

/-- The generator of each inverse image is a source extent. -/
theorem Scale.principal (hf : Scale I J f) (b) (hb : J.c b = b) :
    ∃ a, I.c a = a ∧ ∀ x, f x ⊑ b ↔ x ⊑ a :=
  ⟨_, hf b hb⟩

/-- An arbitrary closed generator agrees with the residual candidate. -/
theorem scale_of_principal
    (h : ∀ b, J.c b = b → ∃ a, I.c a = a ∧ ∀ x, f x ⊑ b ↔ x ⊑ a) : Scale I J f := by
  intro b hb
  obtain ⟨a, ha, he⟩ := h b hb
  rw [residual_principal he]
  exact ⟨ha, he⟩

/-- Bridge to the completion theorem, via principal columns. -/
theorem scale_iff_info (I : Context X U) (J : Context Y V) (f : X → Y) :
    Scale I J f ↔ ∃ g, IsInfomorphism I J f g := by
  rw [principal_completion_iff]
  refine ⟨fun h t ↦ h.principal _ (J.GFG t), fun h ↦ scale_of_principal ?_⟩
  intro b hb
  have e := h (J.F b)
  change ∃ a, I.c a = a ∧ ∀ x, f x ⊑ J.c b ↔ x ⊑ a at e
  rwa [hb] at e

/-- Both components, with transposition reversing the second arrow. -/
theorem both {t : V → U} (h : IsInfomorphism I J f t) :
    Scale I J f ∧ Scale J.transpose I.transpose t :=
  ⟨(scale_iff_info ..).mpr ⟨t, h⟩,
   (scale_iff_info ..).mpr ⟨f, (transpose_infomorphism ..).mp h⟩⟩

/-- Closure compatibility, the extent counit, and monotonicity after closure. -/
theorem three (I : Context X U) (J : Context Y V) (f : X → Y) :
    Scale I J f ↔ (∀ a, f (I.c a) ⊑ J.c (f a)) ∧
      (∀ b, J.c b = b → f (residual f b) ⊑ b) ∧ monotone (fun a ↦ J.c (f a)) := by
  constructor
  · intro h
    have q := (object_completion_iff ..).mp ((scale_iff_info ..).mp h)
    exact ⟨q.continuous, fun b hb ↦ ((h b hb).2 _).mpr rel_refl, q.normalized_mono⟩
  · rintro ⟨ha, hb, hc⟩
    exact (scale_iff_info ..).mpr ((object_completion_iff ..).mpr
      ⟨ha, fun t ↦ hb _ (J.GFG t), hc⟩)

/-- The normalized companion exists and is the only intent-valued choice. -/
theorem canonical (h : Scale I J f) :
    IsInfomorphism I J f (companion I J f) ∧ (∀ t, I.d (companion I J f t) = companion I J f t) ∧
    ∀ k, IsInfomorphism I J f k → (∀ t, I.d (k t) = k t) → companion I J f = k :=
  ⟨completion_sufficient ((object_completion_iff ..).mp ((scale_iff_info ..).mp h)),
   fun _ ↦ I.FGF _, fun _ hk ht ↦ funext fun t ↦ (companion_eq_normalization hk t).trans (ht t)⟩

/-- The identity tests inclusion in the reverse direction on fixed points. -/
theorem identity_test (I : Context X U) (K : Context X V) :
    (Scale I K id ↔ ∀ b, K.c b = b → I.c b = b) ∧
    (Scale I K id ↔ ∀ a, I.c a ⊑ K.c a) := by
  constructor
  · simp only [Scale, id_eq, show residual (id : X → X) = id from funext residual_id,
      iff_self, implies_true, and_true]
  · exact ⟨fun h ↦ ((three I K id).mp h).1, fun h ↦
      (scale_iff_info ..).mpr ⟨_, identity_object_completion I K h⟩⟩

/-- Identity morphism. -/
theorem scale_id (I : Context X U) : Scale I I id :=
  (identity_test I I).1.mpr fun _ h ↦ h

/-- Successive target-extent tests, including closedness. -/
theorem chain (hg : Scale J K g) (hf : Scale I J f) (b) (hb : K.c b = b) :
    I.c (residual f (residual g b)) = residual f (residual g b) ∧
    ∀ a, (g ∘ f) a ⊑ b ↔ a ⊑ residual f (residual g b) :=
  ⟨(hf _ (hg b hb).1).1, fun a ↦ ((hg b hb).2 (f a)).trans ((hf _ (hg b hb).1).2 a)⟩

/-- Contravariant composition only at extents. -/
theorem chain_residual (hg : Scale J K g) (hf : Scale I J f) (b) (hb : K.c b = b) :
    residual (g ∘ f) b = residual f (residual g b) :=
  residual_principal (chain hg hf b hb).2

/-- Ordinary composition. -/
theorem Scale.comp (hg : Scale J K g) (hf : Scale I J f) : Scale I K (g ∘ f) :=
  scale_of_principal fun b hb ↦ ⟨_, chain hg hf b hb⟩

/-- Extent preservation defines a wide subcategory. -/
theorem restrict_comp (hg : Scale J K g) (hf : Scale I J f)
    (ag : ∀ b, J.c b = b → K.c (g b) = g b) (af : ∀ a, I.c a = a → J.c (f a) = f a) :
    Scale I K (g ∘ f) ∧ ∀ a, I.c a = a → K.c ((g ∘ f) a) = (g ∘ f) a :=
  ⟨hg.comp hf, fun a ha ↦ ag _ (af a ha)⟩

/-- The closed values on the entire carrier preserve arbitrary joins into the extent lattice. -/
theorem Scale.norm (h : Scale I J f) :
    PreservesJoins (normalized J f) ∧ ∀ a, normalized J f (I.c a) = normalized J f a :=
  (normalized_join_completion_iff ..).mp ((scale_iff_info ..).mp h)

end ScaleChecks
