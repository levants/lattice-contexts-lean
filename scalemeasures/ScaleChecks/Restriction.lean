module

public import ScaleChecks.Equalizers

/-! # Restricting only the object carrier -/
@[expose] public section
noncomputable section
namespace ScaleChecks
open CharacterizationsChecks LimitsChecks Lean.Order Lean.Order.PartialOrder
open Lean.Order.CompleteLattice
open scoped Std.Internal.Order
universe u
variable {X U Y V E W Z T : Type u}
variable [Lean.Order.CompleteLattice X] [Lean.Order.CompleteLattice U]
variable [Lean.Order.CompleteLattice Y] [Lean.Order.CompleteLattice V]
variable [Lean.Order.CompleteLattice E] [Lean.Order.CompleteLattice W]
variable [Lean.Order.CompleteLattice Z] [Lean.Order.CompleteLattice T]
variable {I : Context X U} {J : Context Y V} {D : Context E W} {K : Context Z T}
variable {f g : X → Y}


/-- Inherited joins on the agreement set. -/
def Ambient (f g : X → Y) := ∀ S : X → Prop, (∀ a, S a → f a = g a) → f (Sup S) = g (Sup S)

/-- The ambient hypothesis follows for any two join homomorphisms. -/
theorem ambient_of_maps (hf : PreservesJoins f) (hg : PreservesJoins g) : Ambient f g := by
  intro S hs
  rw [hf, hg]
  exact sup_congr fun b ↦
    ⟨fun ⟨a, ha, e⟩ ↦ ⟨a, ha, (hs a ha).symm.trans e⟩,
     fun ⟨a, ha, e⟩ ↦ ⟨a, ha, (hs a ha).trans e⟩⟩

omit [Lean.Order.CompleteLattice Y]
/-- View the agreement set as a join-closed subset for the identity closure. -/
def sub (h : Ambient f g) : JoinClosed (id : X → X) :=
  ⟨⟨fun _ ↦ rel_refl, fun _ _ e ↦ e, fun _ ↦ rfl⟩, fun a ↦ f a = g a, fun _ _ ↦ rfl, h⟩

/-- Restrict the incidence and retain all attributes. -/
def cut (I : Context X U) (h : Ambient f g) : Context (sub h).Carrier U where
  incidence a t := I.incidence a.val t
  lower_left h' h'' := I.lower_left h' h''
  lower_right := I.lower_right
  join_left S t hs := by
    rw [(sub h).sup_val]
    exact I.join_left _ t (fun _ ⟨a, ha, e⟩ ↦ e ▸ hs a ha)
  join_right a S hs := I.join_right a.val S hs

/-- The inclusion preserves joins. Its residual is the restricted approximation r. -/
theorem sub_joins (h : Ambient f g) :
    PreservesJoins (fun x : (sub h).Carrier ↦ x.val) := (sub h).sup_val

/-- Both restricted derivations and the closure formula. -/
theorem cut_formulas (I : Context X U) (h : Ambient f g) :
    let r := residual (fun x : (sub h).Carrier ↦ x.val)
    (cut I h).F = I.F ∘ Subtype.val ∧ (cut I h).G = r ∘ I.G ∧
      (cut I h).c = r ∘ I.c ∘ Subtype.val := by
  have e : (cut I h).G = residual (fun x : (sub h).Carrier ↦ x.val) ∘ I.G :=
    funext fun t ↦ sup_congr fun x ↦ I.incidence_iff_le_G x.val t
  exact ⟨rfl, e, funext fun x ↦ congrFun e (I.F x.val)⟩

/-- Universal factorization with the inherited order. -/
theorem restricted_equalizer (I : Context X U) (h : Ambient f g) :
    IsEq I f g (cut I h) Subtype.val := by
  let M := sub h
  let R := cut I h
  have inc : Scale R I Subtype.val :=
    (scale_iff_info ..).mpr ⟨id, fun _ _ ↦ Iff.rfl⟩
  refine ⟨inc, fun x ↦ x.property, ?_⟩
  intro Z T _ _ K a ha e
  let k : Z → M.Carrier := fun z ↦ ⟨a z, e z⟩
  refine ⟨k, ⟨?_, rfl⟩, fun l hl ↦ funext fun z ↦ Subtype.ext (congrFun hl.2 z)⟩
  obtain ⟨t, ht⟩ := (scale_iff_info ..).mp ha
  exact (scale_iff_info ..).mpr ⟨t, ht⟩

/-- The identity equalizes coinciding functions. -/
theorem eq_same (I : Context X U) (f : X → Y) : IsEq I f f I id :=
  ⟨scale_id I, fun _ ↦ rfl, fun _ a ha _ ↦ ⟨a, ⟨ha, rfl⟩, fun _ h ↦ h.2⟩⟩

/-- Mutual invertibility for identity-on-object maps. -/
theorem mutual_id (I : Context X U) (K : Context X V) :
    Scale I K id ∧ Scale K I id ↔ I.c = K.c := by
  rw [(identity_test I K).2, (identity_test K I).2]
  exact ⟨fun h ↦ funext fun a ↦ rel_antisymm (h.1 a) (h.2 a),
    fun h ↦ by rw [h]; exact ⟨fun _ ↦ rel_refl, fun _ ↦ rel_refl⟩⟩

end ScaleChecks
end
