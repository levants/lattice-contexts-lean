module

public import CharacterizationsChecks.Examples
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.LinearAlgebra.Prod

/-!
# Vector spaces and the span-context example

The vector-space, submodule, span and linear-map structures are Mathlib's standard structures.
The resulting span context is the same lattice-theoretic construction used by the core project.
-/

@[expose] public section

universe u v w

namespace CharacterizationsChecks.MathlibAlgebra

open scoped Std.Internal.Order

variable {F : Type u} [Field F]
variable {E : Type v} [AddCommGroup E] [Module F E]
variable {H : Type w} [AddCommGroup H] [Module F H]

/-- Linear span is a closure on the full powerset, including the empty subset. -/
noncomputable def spanClosure (F : Type u) [Field F] (E : Type v)
    [AddCommGroup E] [Module F E] : ClosureSpace (E → Prop) where
  c A := (Submodule.span F A : Set E)
  laws := {
    extensive := fun _ _ h ↦ Submodule.subset_span h
    mono := fun _ _ h ↦ Submodule.span_mono h
    idem := fun A ↦ congrArg (fun P : Submodule F E ↦ (P : Set E))
      (Submodule.span F A).span_eq }

/-- The exact span transport equality from Example 5.8. -/
theorem image_span (T : E →ₗ[F] H) (A : Set E) :
    image (fun x ↦ T x) (Submodule.span F A : Set E) =
      (Submodule.span F (image (fun x ↦ T x) A) : Set H) :=
  (Submodule.map_coe T (Submodule.span F A)).symm.trans
    (congrArg (fun P : Submodule F H ↦ (P : Set H)) (Submodule.map_span T A))

theorem linear_closure_continuous (T : E →ₗ[F] H) (A : E → Prop) :
    Lean.Order.PartialOrder.rel (image (fun x ↦ T x) ((spanClosure F E).c A))
      ((spanClosure F H).c (image (fun x ↦ T x) A)) := by
  intro y hy
  change image (fun x ↦ T x) (Submodule.span F A : Set E) y at hy
  change (Submodule.span F (image (fun x ↦ T x) A) : Set H) y
  exact Eq.mp (congrFun (image_span T A) y) hy

/-- The actual infomorphism has direct image and closed inverse image as components. -/
noncomputable def linearHom (T : E →ₗ[F] H) :
    Hom (spanClosure F E).theta (spanClosure F H).theta :=
  pointHom (spanClosure F E) (spanClosure F H) (fun x ↦ T x)
    (linear_closure_continuous T)

theorem linearHom_obj (T : E →ₗ[F] H) (A : Set E) :
    (linearHom T).obj A = image (fun x ↦ T x) A := rfl

theorem linearHom_attr (T : E →ₗ[F] H) (P : (spanClosure F H).Attrs) :
    ((linearHom T).attr P).val.val = preimage (fun x ↦ T x) P.val.val := rfl

/-- The fixed-point attributes correspond bijectively to reverse-ordered submodules. -/
noncomputable def attributesEquiv : (spanClosure F E).Attrs ≃ OrderDual (Submodule F E) where
  toFun P := OrderDual.toDual (Submodule.span F P.val.val)
  invFun P := ⟨⟨((OrderDual.ofDual P : Submodule F E) : Set E),
    congrArg (fun Q : Submodule F E ↦ (Q : Set E)) (OrderDual.ofDual P).span_eq⟩⟩
  left_inv P := Dual.ext (Subtype.ext P.val.property)
  right_inv P := congrArg OrderDual.toDual (OrderDual.ofDual P).span_eq

theorem attributes_order (P Q : (spanClosure F E).Attrs) :
    Lean.Order.PartialOrder.rel P Q ↔ attributesEquiv P ≤ attributesEquiv Q := by
  constructor
  · intro h
    exact Submodule.span_mono h
  · intro h x hx
    have hp : (Submodule.span F P.val.val : Set E) = P.val.val := P.val.property
    exact hp ▸ h (Submodule.subset_span hx)

/-- The induced maps are the standard image/preimage adjunction on submodules. -/
theorem submodule_adjunction (T : E →ₗ[F] H) :
    GaloisConnection (Submodule.map T) (Submodule.comap T) :=
  fun _ _ ↦ Submodule.map_le_iff_le_comap

theorem image_submodule_closed (T : E →ₗ[F] H) (P : Submodule F E) :
    (spanClosure F H).c (image (fun x ↦ T x) (P : Set E)) =
      image (fun x ↦ T x) (P : Set E) := by
  have he := image_span T (P : Set E)
  rw [P.span_eq] at he
  exact he.symm

theorem linear_left_submodule (T : E →ₗ[F] H) (P : Submodule F E) :
    (spanClosure F H).c ((linearHom T).obj (P : Set E)) = (P.map T : Set H) := by
  change (spanClosure F H).c (image (fun x ↦ T x) (P : Set E)) = (P.map T : Set H)
  rw [image_submodule_closed]
  exact (Submodule.map_coe T P).symm

theorem linear_right_submodule (T : E →ₗ[F] H) (P : Submodule F H) :
    ((linearHom T).attr (attributesEquiv.symm (OrderDual.toDual P))).val.val =
      (P.comap T : Set E) := rfl

theorem span_empty : (spanClosure F E).c (∅ : Set E) = ({0} : Set E) := by
  simp [spanClosure]
  rfl

/-- In the projection example, inverse image of zero is exactly the stated kernel. -/
theorem projection_zero_preimage :
    preimage (fun x : F × F ↦ (LinearMap.fst F F F) x) ({0} : Set F) =
      ({0} : Set F) ×ˢ (Set.univ : Set F) := by
  ext x
  simp [preimage]
  change (x.1 = 0) ↔ (x.1 = 0 ∧ True)
  exact ⟨fun h ↦ ⟨h, True.intro⟩, fun h ↦ h.1⟩

theorem projection_kernel :
    LinearMap.ker (LinearMap.fst F F F) =
      (⊥ : Submodule F F).prod (⊤ : Submodule F F) := by
  ext x
  simp

end CharacterizationsChecks.MathlibAlgebra
