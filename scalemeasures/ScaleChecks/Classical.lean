module

public import ScaleChecks.Comparison
public import CharacterizationsChecks.Powersets
public import Mathlib.Topology.Order

/-!
# Classical, closure-space and topological scale measures

The comparisons are on hom-sets. The same predicate carrier represents a subset in a classical
derivation and a lattice element in a powerset context. Point maps act by direct image, with
inverse image on the right. All powerset formulas allow empty sets.
-/

@[expose] public section

universe u v w x y z

namespace ScaleChecks.Classical
open CharacterizationsChecks BondChecks Lean.Order Lean.Order.PartialOrder
open scoped Std.Internal.Order

variable {X : Type u} {U : Type v} {Y : Type w} {V : Type x} {Z : Type y} {W : Type z}
variable {M : X → U → Prop} {N : Y → V → Prop} {L : Z → W → Prop}
variable {f : X → Y} {g : Y → Z}

/-- The inverse-image definition on point sets. The equality `raw_c` gives double derivation. -/
def PointScale (M : X → U → Prop) (N : Y → V → Prop) (f : X → Y) : Prop :=
  ∀ B, (power N).c B = B → (power M).c (preimage f B) = preimage f B

/-- Identity of classical scale measures. -/
theorem point_id (M : X → U → Prop) : PointScale M M id := fun _ h ↦ h

/-- Inverse images compose in reverse order. -/
theorem point_comp (hg : PointScale N L g) (hf : PointScale M N f) :
    PointScale M L (g ∘ f) := fun B h ↦ hf (preimage g B) (hg B h)

/-- The residual candidate agrees with inverse image on every subset. -/
theorem residual_image (f : X → Y) (B : Y → Prop) :
    residual (image f) B = preimage f B :=
  residual_principal (fun A ↦ image_preimage_adjunction f A B)

/-- Preimages of derived sets for a point infomorphism. -/
theorem preimage_down (a : PointInfo M N) (B : V → Prop) :
    preimage a.obj (down N B) = down M (image a.attr B) := by
  funext p
  apply propext
  constructor
  · intro h _ ⟨v, hv, he⟩
    exact he ▸ (a.law p v).mpr (h v hv)
  · intro h v hv
    exact (a.law p v).mp (h _ ⟨v, hv, rfl⟩)

/-- Forgetting the second component lands in classical scale measures. -/
theorem forget (a : PointInfo M N) : PointScale M N a.obj := by
  intro B h
  have e := (raw_c N B).symm.trans h
  rw [← e, preimage_down, ← power_G]
  exact (power M).GFG _

/-- The upper left square and the two forgetful functor laws on components. -/
theorem forget_laws (a : PointInfo M N) (b : PointInfo N L) :
    a.lift.obj = image a.obj ∧ (PointInfo.id M).obj = id ∧
      (PointInfo.comp b a).obj = b.obj ∘ a.obj := ⟨rfl, rfl, rfl⟩

/-- A point companion must represent each inverse column by one source attribute. -/
theorem companion_criterion (M : X → U → Prop) (N : Y → V → Prop) (f : X → Y) :
    (∃ a : PointInfo M N, a.obj = f) ↔
      ∀ t, ∃ s, (fun p ↦ M p s) = preimage f (fun q ↦ N q t) := by
  constructor
  · rintro ⟨a, rfl⟩ t
    exact ⟨a.attr t, funext fun p ↦ propext (a.law p t)⟩
  · intro h
    exact ⟨⟨f, fun t ↦ (h t).choose, fun p t ↦
      (congrFun (h t).choose_spec p).to_iff⟩, rfl⟩

/-- Faithfulness after attribute clarification. -/
theorem clarified_faithful (distinct : Function.Injective (fun s p ↦ M p s))
    (a b : PointInfo M N) (h : a.obj = b.obj) : a = b := by
  apply PointInfo.ext h
  funext t
  apply distinct
  funext p
  apply propext
  change M p (a.attr t) ↔ M p (b.attr t)
  rw [a.law, b.law, h]

/-- The original classical incidence is unchanged on the closed carriers of the lift. -/
theorem closed_rectangle (M : X → U → Prop) (A : (power M).Extent) (B : (power M).Intent) :
    (power M).concept.incidence A B ↔ ∀ p, A.val p → ∀ t, B.val t → M p t :=
  (power M).concept_incidence_iff A B

/-- Concept pairs have literally the two ordinary derivation equations. -/
theorem classical_pairs (M : X → U → Prop) (A : X → Prop) (B : U → Prop) :
    ((power M).G B = A ∧ (power M).F A = B) ↔ (down M B = A ∧ up M A = B) := by
  rw [power_G, power_F]

/-- The normalized adjunction for a classical scale measure in ordinary set coordinates. -/
theorem closed_image_adjunction (hf : PointScale M N f) :
    Adjunction (conceptLeft (power N) (image f) (power M))
      (fun B : (power N).Extent ↦
        (⟨preimage f B.val, hf B.val B.property⟩ : (power M).Extent)) := by
  intro A B
  exact ((power N).c_closure.le_closed_iff B.property).trans
    (image_preimage_adjunction f A.val B.val)

/-- Normalization after direct image is ordinary double derivation. -/
theorem closed_image (M : X → U → Prop) (N : Y → V → Prop) (f : X → Y)
    (A : (power M).Extent) :
    (conceptLeft (power N) (image f) (power M) A).val = down N (up N (image f A.val)) :=
  raw_c N _

/-- The induced classical bond has object rows and inverse-image columns. -/
noncomputable def pointBond (hf : PointScale M N f) : ClassicalBond M N where
  rel p t := N (f p) t
  row_closed p := raw_row_closed N (f p)
  col_closed t := hf _ (raw_column_closed N t)

/-- The classical bond assignment takes the identity function to the identity bond. -/
theorem pointBond_id (M : X → U → Prop) :
    pointBond (point_id M) = ClassicalBond.id M :=
  ClassicalBond.ext fun p t ↦ (ClassicalBond.id_incidence M p t).symm

/-- Classical bond composition agrees with ordinary composition of scale measures. -/
theorem pointBond_comp (hg : PointScale N L g) (hf : PointScale M N f) :
    pointBond (point_comp hg hf) = ClassicalBond.comp (pointBond hg) (pointBond hf) := by
  apply ClassicalBond.ext
  intro p t
  rw [ClassicalBond.comp_incidence]
  change L (g (f p)) t ↔ ∀ q, down N (N (f p)) q → L (g q) t
  constructor
  · intro h q hq
    let C := preimage g (fun z ↦ L z t)
    have hc : down N (up N C) = C :=
      (raw_c N C).symm.trans (hg _ (raw_column_closed L t))
    have hmem : down N (up N C) q := fun v hv ↦ hq v (hv (f p) h)
    exact Eq.mp (congrFun hc q) hmem
  · exact fun h ↦ h (f p) (fun _ hv ↦ hv)

/-- The upper right square for any companion of the direct image. -/
theorem rectangle_square (hf : PointScale M N f) (a : Info (power M) (power N))
    (h : a.obj = image f) : (pointBond hf).lift = a.induced := by
  apply Bond.ext
  intro A B
  rw [Info.induced_incidence, h]
  constructor
  · intro h _ ⟨p, hp, he⟩ t ht
    exact he ▸ h p hp t ht
  · intro h p hp t ht
    exact h _ ⟨p, hp, rfl⟩ t ht

/-- The defining equivalence is automatic for direct image, even at nonclosed subsets. -/
theorem classical_iff (M : X → U → Prop) (N : Y → V → Prop) (f : X → Y) :
    Scale (power M) (power N) (image f) ↔ PointScale M N f := by
  constructor
  · intro h B hB
    have e := (h B hB).1
    rwa [residual_image] at e
  · intro h B hB
    rw [residual_image]
    exact ⟨h B hB, fun A ↦ image_preimage_adjunction f A B⟩

/-- The square applies in particular to the normalized companion in the definition of Q. -/
theorem lift_bond (hf : PointScale M N f) :
    (pointBond hf).lift =
      (Info.mk (image f) _ (canonical ((classical_iff M N f).mpr hf)).1).induced :=
  rectangle_square hf _ rfl

/-- On the total singleton incidence, complementation is reversal of its powerset chain. -/
theorem lifts_not_full :
    let R := fun (_ _ : Unit) ↦ True
    let rev := fun (A : Unit → Prop) p ↦ ¬A p
    IsInfomorphism (power R) (power R) rev id ∧ Scale (power R) (power R) rev ∧
      ¬∃ s : Unit → Unit, image s = rev := by
  intro R rev
  have h : IsInfomorphism (power R) (power R) rev id :=
    fun _ _ ↦ ⟨fun _ _ _ _ _ ↦ trivial, fun _ _ _ _ _ ↦ trivial⟩
  refine ⟨h, (both h).1, ?_⟩
  rintro ⟨s, e⟩
  have hm : image s (fun _ ↦ False) () :=
    Eq.mpr (congrFun (congrFun e (fun _ ↦ False)) ()) (fun h ↦ h)
  exact hm.choose_spec.1

/-- Attribute transposition gives different companions of a single point identity. -/
theorem forget_not_faithful :
    let R := fun (_ : Unit) (_ : Bool) ↦ True
    ∃ a b : PointInfo R R, a.obj = b.obj ∧ a ≠ b := by
  intro R
  refine ⟨PointInfo.id R, ⟨id, Bool.not, fun _ _ ↦ Iff.rfl⟩, rfl, ?_⟩
  intro e
  have he : false = true := congrArg (fun a : PointInfo R R ↦ a.attr false) e
  contradiction

/-- On the two-point diagonal, all subsets are extents. -/
theorem diagonal_closed (A : Bool → Prop) : (power (@Eq Bool)).c A = A := by
  apply rel_antisymm _ ((power (@Eq Bool)).le_c A)
  rw [raw_c]
  intro b h
  by_contra hb
  have he : b = !b := h (!b) (by
    intro a ha
    cases a <;> cases b <;> simp_all)
  cases b <;> contradiction

/-- For empty incidence with one attribute only the two trivial extents remain. -/
theorem empty_closed (A : Bool → Prop) :
    (power (fun (_ : Bool) (_ : Unit) ↦ False)).c A = A ↔
      A = (fun _ ↦ False) ∨ A = (fun _ ↦ True) := by
  rw [raw_c]
  constructor
  · intro h
    by_cases ha : ∃ x, A x
    · obtain ⟨x, hx⟩ := ha
      right
      apply funext
      intro p
      exact propext ⟨fun _ ↦ trivial, fun _ ↦ Eq.mp (congrFun h p)
        (fun _ ht ↦ (ht x hx).elim)⟩
    · exact Or.inl (funext fun x ↦ propext ⟨fun hx ↦ ha ⟨x, hx⟩, False.elim⟩)
  · rintro (rfl | rfl)
    · exact funext fun _ ↦ propext ⟨fun h ↦ h () (fun _ hx ↦ hx), False.elim⟩
    · exact funext fun _ ↦ propext ⟨fun _ ↦ trivial, fun _ _ ht ↦ ht false trivial⟩

/-- Distinct columns do not ensure fullness, even for the identity point map. -/
theorem forget_not_full :
    let M := @Eq Bool
    let N := fun (_ : Bool) (_ : Unit) ↦ False
    Function.Injective (fun t p ↦ M p t) ∧ PointScale M N id ∧
      ¬∃ a : PointInfo M N, a.obj = id := by
  intro M N
  refine ⟨fun s t e ↦ Eq.mp (congrFun e s) (show M s s from rfl),
    fun _ _ ↦ diagonal_closed _, ?_⟩
  rintro ⟨a, _⟩
  exact (a.law (a.attr ()) ()).mp rfl

/-- In the lift, the conjunction of the diagonal attributes represents the empty extent. -/
theorem diagonal_conjunction : down (@Eq Bool) (fun _ ↦ True) = (fun _ ↦ False) := by
  funext p
  apply propext
  refine ⟨fun h ↦ ?_, False.elim⟩
  exact Bool.false_ne_true ((h false trivial).symm.trans (h true trivial))

/-- The full bond on a singleton with empty incidence cannot come from a point map. -/
theorem pointBond_not_full :
    let R := fun (_ _ : Unit) ↦ False
    ∃ b : ClassicalBond R R, (∀ p t, b.rel p t) ∧
      ∀ (s : Unit → Unit) (hs : PointScale R R s), pointBond hs ≠ b := by
  intro R
  let b : ClassicalBond R R := {
    rel := fun _ _ ↦ True
    row_closed := fun _ ↦ funext fun _ ↦ propext ⟨fun _ ↦ trivial,
      fun _ ↦ (power R).le_d (fun _ ↦ True) _ trivial⟩
    col_closed := fun _ ↦ funext fun _ ↦ propext ⟨fun _ ↦ trivial,
      fun _ ↦ (power R).le_c (fun _ ↦ True) _ trivial⟩ }
  refine ⟨b, fun _ _ ↦ trivial, ?_⟩
  intro s hs e
  exact Eq.mpr (congrArg (fun r : ClassicalBond R R ↦ r.rel () ()) e) trivial

/-- A total two-object incidence identifies the identity and the reversal as bonds. -/
theorem pointBond_not_faithful :
    let R := fun (_ : Bool) (_ : Unit) ↦ True
    ∃ h : PointScale R R Bool.not, (id : Bool → Bool) ≠ Bool.not ∧
      pointBond (point_id R) = pointBond h := by
  intro R
  refine ⟨forget (⟨Bool.not, id, fun _ _ ↦ Iff.rfl⟩ : PointInfo R R), ?_,
    ClassicalBond.ext fun _ _ ↦ Iff.rfl⟩
  intro e
  exact Bool.false_ne_true (congrFun e false)

section Closure
variable {A : Type u} {B : Type v} [Lean.Order.CompleteLattice A] [Lean.Order.CompleteLattice B]
variable (C : ClosureSpace A) (D : ClosureSpace B) {s : A → B}

/-- For arbitrary-join maps the only test is closedness of the right adjoint on fixed points. -/
theorem theta_residual (hs : PreservesJoins s) :
    Scale C.theta D.theta s ↔ ∀ b, D.c b = b → C.c (residual s b) = residual s b := by
  simp only [Scale, C.theta_c, D.theta_c]
  exact ⟨fun h b hb ↦ (h b hb).1,
    fun h b hb ↦ ⟨h b hb, fun a ↦ preservesJoins_adjunction hs a b⟩⟩

/-- The compatibility test for join-preserving maps of closure systems. -/
theorem theta_iff (hs : PreservesJoins s) :
    Scale C.theta D.theta s ↔ ∀ a, s (C.c a) ⊑ D.c (s a) :=
  (theta_residual C D hs).trans (C.continuous_iff_right_closed D
    (preservesJoins_adjunction hs)).symm

end Closure

/-- With identity closures, constant top is compatible but violates the counit at bottom. -/
theorem compatibility_insufficient :
    let C := ClosureSpace.identityClosure (Unit → Prop)
    let s := fun (_ : Unit → Prop) (_ : Unit) ↦ True
    let b := fun (_ : Unit) ↦ False
    (∀ A, s (C.c A) ⊑ C.c (s A)) ∧ residual s b = b ∧ ¬s (residual s b) ⊑ b ∧
      ¬Scale C.theta C.theta s := by
  intro C s b
  have fail : ¬s (residual s b) ⊑ b := fun h ↦ h () trivial
  refine ⟨fun _ ↦ rel_refl, ?_, fail, fun h ↦
    fail (((three _ _ _).mp h).2.1 b (C.theta_c b))⟩
  apply rel_antisymm
  · exact sup_le _ (fun _ h ↦ (h () trivial).elim)
  · exact fun _ hx ↦ hx.elim

/-- Continuity of point functions is equivalent to the scale condition on direct images. -/
theorem point_iff (C : ClosureSpace (X → Prop)) (D : ClosureSpace (Y → Prop)) (f : X → Y) :
    Scale C.theta D.theta (image f) ↔ ∀ A, image f (C.c A) ⊑ D.c (image f A) :=
  theta_iff C D (image_preservesJoins f)

/-- The continuous point map also preserves closed sets by inverse image. -/
theorem point_preimage_iff (C : ClosureSpace (X → Prop)) (D : ClosureSpace (Y → Prop))
    (f : X → Y) :
    Scale C.theta D.theta (image f) ↔
      ∀ B, D.c B = B → C.c (preimage f B) = preimage f B :=
  (point_iff C D f).trans (C.continuous_iff_right_closed D (image_preimage_adjunction f))

/-- Closed sets of a Mathlib topological space, represented by predicates. -/
noncomputable def topClosure (X : Type u) [TopologicalSpace X] : ClosureSpace (X → Prop) where
  c A x := x ∈ closure (Set.ofPred A)
  laws := {
    extensive := fun _ ↦ subset_closure
    mono := fun _ _ h ↦ closure_mono h
    idem := fun _ ↦ congrArg Set.Mem closure_closure }

/-- Relate Mathlib continuity to direct images between closed-set contexts. -/
theorem topology_iff [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) :
    Scale (topClosure X).theta (topClosure Y).theta (image f) ↔ Continuous f := by
  rw [point_iff]
  exact ⟨fun h ↦ continuous_iff_image_closure_subset_closure_image.mpr fun A ↦ h (· ∈ A),
    fun h A ↦ continuous_iff_image_closure_subset_closure_image.mp h (Set.ofPred A)⟩

/-- The scale lift of a continuous map forgets only its unique inverse-image companion. -/
theorem top_factorization [TopologicalSpace X] [TopologicalSpace Y] (hf : Continuous f) :
    let C := topClosure X
    let D := topClosure Y
    let a := pointHom C D f ((point_iff C D f).mp ((topology_iff f).mpr hf))
    a.obj = image f ∧ Scale C.theta D.theta a.obj ∧
      (∀ B, (a.attr B).val.val = preimage f B.val.val) ∧
      ∀ k, IsInfomorphism C.theta D.theta a.obj k → k = a.attr := by
  intro C D a
  exact ⟨rfl, (both a.law).1, fun _ ↦ rfl,
    fun _ h ↦ C.theta_companion_unique D h a.law⟩

/-- Mathlib orders topologies by reverse inclusion, thus the domain is finer. -/
theorem topology_identity (t₁ t₂ : TopologicalSpace X) :
    let C := @topClosure X t₁
    let D := @topClosure X t₂
    (Scale C.theta D.theta id ↔ ∀ A, C.c A ⊑ D.c A) ∧
      (Scale C.theta D.theta id ↔ t₁ ≤ t₂) := by
  intro C D
  have h := @topology_iff X X t₁ t₂ (fun x ↦ x)
  rw [image_id] at h
  refine ⟨?_, h.trans continuous_id_iff_le⟩
  simpa only [C.theta_c, D.theta_c] using (identity_test C.theta D.theta).2

/-- Discrete to indiscrete identity need not send a closed singleton to a closed set. -/
theorem nonclosed_image :
    @Continuous Bool Bool ⊥ ⊤ id ∧ @IsClosed Bool ⊥ ({false} : Set Bool) ∧
    ¬@IsClosed Bool ⊤ (id '' ({false} : Set Bool)) := by
  refine ⟨continuous_top, ?_, ?_⟩
  · let _ : TopologicalSpace Bool := ⊥
    exact isClosed_discrete _
  · let _ : TopologicalSpace Bool := ⊤
    intro h
    have e := (closure_indiscrete ((Set.singleton_nonempty false).image id)).symm.trans
      h.closure_eq
    have hm : true ∈ id '' ({false} : Set Bool) := e ▸ Set.mem_univ true
    obtain ⟨a, ha, he⟩ := hm
    exact Bool.false_ne_true ((show a = false from ha).symm.trans he)

/-- Sending the unique point to both points is a complete join map of discrete powersets,
but cannot be direct image of a function. This witnesses non-fullness also for closure spaces. -/
theorem topology_not_full :
    let C := @topClosure Unit ⊥
    let D := @topClosure Bool ⊥
    let r := fun (A : Unit → Prop) (_ : Bool) ↦ A ()
    PreservesJoins r ∧ Scale C.theta D.theta r ∧ ¬∃ f : Unit → Bool, image f = r := by
  intro C D r
  let _ : TopologicalSpace Unit := ⊥
  let _ : TopologicalSpace Bool := ⊥
  have hr : PreservesJoins r := by
    apply adjunction_preservesJoins (h := fun B (_ : Unit) ↦ ∀ b, B b)
    intro A B
    constructor
    · intro h p hp b
      cases p
      exact h b hp
    · exact fun h b hb ↦ h () hb b
  refine ⟨hr, (theta_iff C D hr).mpr ?_, ?_⟩
  · intro A
    have e : C.c A = A := congrArg Set.Mem (isClosed_discrete (Set.ofPred A)).closure_eq
    rw [e]
    exact D.laws.extensive _
  · rintro ⟨f, he⟩
    have hall (b : Bool) : f () = b := by
      have hm : image f (fun _ ↦ True) b :=
        Eq.mpr (congrFun (congrFun he (fun _ ↦ True)) b) trivial
      obtain ⟨x, _, hx⟩ := hm
      cases x
      exact hx
    exact Bool.false_ne_true ((hall false).symm.trans (hall true))

namespace Bundled
open BondChecks.Categorical CategoryTheory ScaleChecks.Comparison.Bundled
noncomputable section

/-- Classical contexts with point scale measures. -/
structure PointContext where
  original : ClassicalContext.{u}

instance : Category PointContext.{u} where
  Hom C D := {f : C.original.objects → D.original.objects //
    PointScale C.original.incidence D.original.incidence f}
  id C := ⟨id, point_id C.original.incidence⟩
  comp f g := ⟨g.val ∘ f.val, point_comp g.property f.property⟩
  id_comp _ := Subtype.ext rfl
  comp_id _ := Subtype.ext rfl
  assoc _ _ _ := Subtype.ext rfl

/-- The classical forgetful functor. -/
def pointForget : ClassicalInfoContext.{u} ⥤ PointContext.{u} where
  obj C := ⟨C.original⟩
  map a := ⟨a.obj, forget a⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Rectangle lifting on objects, direct image on functions. -/
def pointLift : PointContext.{u} ⥤ ExactContext.{u} where
  obj C := ⟨powerObject C.original⟩
  map f := ⟨image f.val, (classical_iff _ _ _).mpr f.property⟩
  map_id _ := Subtype.ext image_id
  map_comp f g := Subtype.ext (image_comp f.val g.val)

instance : pointLift.{u}.Faithful where
  map_injective h := Subtype.ext (image_faithful (congrArg Subtype.val h))

/-- The upper left square as a functor equality. -/
theorem upper_left : classicalInfoPower.{u} ⋙ dropAttr = pointForget ⋙ pointLift :=
  Functor.hext (fun _ ↦ rfl) (fun _ _ _ ↦ HEq.rfl)

/-- Classical bonds induced by scale measures. -/
def pointInduced : PointContext.{u} ⥤ ClassicalContext.{u} where
  obj C := C.original
  map f := pointBond f.property
  map_id C := pointBond_id C.original.incidence
  map_comp f g := pointBond_comp g.property f.property

/-- The upper right square as a functor equality. -/
theorem upper_right : pointInduced.{u} ⋙ classicalPower = pointLift ⋙ induced :=
  Functor.hext (fun _ ↦ rfl) (fun _ _ f ↦ heq_of_eq (lift_bond f.property))

/-- Closure operators on full powersets with no topological axioms. -/
structure Space where
  points : Type u
  system : ClosureSpace (points → Prop)

instance : Category Space.{u} where
  Hom C D := {f : C.points → D.points //
    ∀ A, image f (C.system.c A) ⊑ D.system.c (image f A)}
  id C := ⟨id, by
    intro A
    rw [show image (id : C.points → C.points) = id from image_id]
    exact rel_refl⟩
  comp {C D E} f g := ⟨g.val ∘ f.val,
    point_continuous_comp C.system D.system E.system f.val g.val f.property g.property⟩
  id_comp _ := Subtype.ext rfl
  comp_id _ := Subtype.ext rfl
  assoc _ _ _ := Subtype.ext rfl

/-- Direct image with the inverse-image companion on closed attributes. -/
def thetaInfo : Space.{u} ⥤ FunctionalContext.{u} where
  obj C := ⟨ofContext C.system.theta⟩
  map {C D} f := fromCompanion (pointHom C.system D.system f.val f.property)
  map_id C := congrArg fromCompanion (pointHom_id C.system _)
  map_comp {C D E} f g := congrArg fromCompanion
    (pointHom_comp C.system D.system E.system f.val g.val f.property g.property _)

/-- Direct image alone. -/
def thetaScale : Space.{u} ⥤ ExactContext.{u} where
  obj C := ⟨ofContext C.system.theta⟩
  map {C D} f := ⟨image f.val, (point_iff C.system D.system f.val).mpr f.property⟩
  map_id _ := Subtype.ext image_id
  map_comp f g := Subtype.ext (image_comp f.val g.val)

instance : thetaScale.{u}.Faithful where
  map_injective h := Subtype.ext (image_faithful (congrArg Subtype.val h))

/-- The factorization already holds for closure spaces. -/
theorem theta_factor : thetaInfo.{u} ⋙ dropAttr = thetaScale :=
  Functor.hext (fun _ ↦ rfl) (fun _ _ _ ↦ HEq.rfl)

/-- Bundled Mathlib topologies, with Mathlib continuity as the morphism predicate. -/
structure Top where
  points : Type u
  topology : TopologicalSpace points

attribute [local instance] Top.topology

instance : Category Top.{u} where
  Hom C D := {f : C.points → D.points // Continuous f}
  id _ := ⟨id, continuous_id⟩
  comp f g := ⟨g.val ∘ f.val, g.property.comp f.property⟩
  id_comp _ := Subtype.ext rfl
  comp_id _ := Subtype.ext rfl
  assoc _ _ _ := Subtype.ext rfl

/-- Topological spaces embed fully and faithfully as closure spaces. -/
def asSpace : Top.{u} ⥤ Space.{u} where
  obj C := ⟨C.points, topClosure C.points⟩
  map f := ⟨f.val, (point_iff _ _ f.val).mp ((topology_iff f.val).mpr f.property)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance : asSpace.{u}.Faithful where
  map_injective := by
    intro C D f g h
    have e := congrArg (fun a : asSpace.obj C ⟶ asSpace.obj D ↦ a.val) h
    exact Subtype.ext e

instance : asSpace.{u}.Full where
  map_surjective {C D} f :=
    ⟨⟨f.val, (topology_iff (X := C.points) (Y := D.points) f.val).mp
      ((point_iff _ _ f.val).mpr f.property)⟩, Subtype.ext rfl⟩

/-- The functor T of the topological corollary. -/
def topScale : Top.{u} ⥤ ExactContext.{u} := asSpace ⋙ thetaScale

instance : topScale.{u}.Faithful := by unfold topScale; infer_instance

/-- T is the composite of the point infomorphism lift and the forgetful functor. -/
theorem top_square : (asSpace.{u} ⋙ thetaInfo) ⋙ dropAttr = topScale := by
  exact congrArg (fun F ↦ asSpace ⋙ F) theta_factor

/-- Failure of fullness in the category of spaces already occurs on two discrete spaces. -/
theorem top_not_full : ¬topScale.{0}.Full := by
  intro h
  let C : Top := ⟨Unit, ⊥⟩
  let D : Top := ⟨Bool, ⊥⟩
  let r : topScale.obj C ⟶ topScale.obj D :=
    ⟨fun A _ ↦ A (), topology_not_full.2.1⟩
  obtain ⟨f, hf⟩ := h.map_surjective r
  exact topology_not_full.2.2 ⟨f.val, congrArg Subtype.val hf⟩

/-- The same witness rules out fullness for all closure spaces. -/
theorem closure_not_full : ¬thetaScale.{0}.Full := by
  intro h
  apply top_not_full
  unfold topScale
  infer_instance

/-- The two powerset lifts both miss the reversal example. -/
theorem power_not_full : ¬classicalInfoPower.{0}.Full ∧ ¬pointLift.{0}.Full := by
  let C : ClassicalContext := ⟨Unit, Unit, fun _ _ ↦ True⟩
  let rev := fun (A : Unit → Prop) p ↦ ¬A p
  constructor
  · intro h
    let D : ClassicalInfoContext := ⟨C⟩
    let a : classicalInfoPower.obj D ⟶ classicalInfoPower.obj D :=
      ⟨rev, id, lifts_not_full.1⟩
    obtain ⟨f, hf⟩ := h.map_surjective a
    exact lifts_not_full.2.2 ⟨f.obj, congrArg Info.obj hf⟩
  · intro h
    let D : PointContext := ⟨C⟩
    let a : pointLift.obj D ⟶ pointLift.obj D := ⟨rev, lifts_not_full.2.1⟩
    obtain ⟨f, hf⟩ := h.map_surjective a
    exact lifts_not_full.2.2 ⟨f.val, congrArg Subtype.val hf⟩

/-- The obstructions for the classical forgetful functor use different incidences. -/
theorem pointForget_limits : ¬pointForget.{0}.Full ∧ ¬pointForget.{0}.Faithful := by
  constructor
  · intro h
    let C : ClassicalInfoContext := ⟨⟨Bool, Bool, Eq⟩⟩
    let D : ClassicalInfoContext := ⟨⟨Bool, Unit, fun _ _ ↦ False⟩⟩
    let a : pointForget.obj C ⟶ pointForget.obj D := ⟨id, forget_not_full.2.1⟩
    obtain ⟨f, hf⟩ := h.map_surjective a
    have e := congrArg (fun m : pointForget.obj C ⟶ pointForget.obj D ↦ m.val) hf
    exact forget_not_full.2.2 ⟨f, e⟩
  · intro h
    let C : ClassicalInfoContext := ⟨⟨Unit, Bool, fun _ _ ↦ True⟩⟩
    obtain ⟨a, b, he, hn⟩ := forget_not_faithful
    let f : C ⟶ C := a
    let g : C ⟶ C := b
    have e : pointForget.map f = pointForget.map g := Subtype.ext he
    exact hn (pointForget.map_injective e)

/-- Analogous failure of fullness and faithfulness for classical induced bonds. -/
theorem pointInduced_limits : ¬pointInduced.{0}.Full ∧ ¬pointInduced.{0}.Faithful := by
  constructor
  · intro h
    let C : PointContext := ⟨⟨Unit, Unit, fun _ _ ↦ False⟩⟩
    obtain ⟨b, _, hn⟩ := pointBond_not_full
    let r : pointInduced.obj C ⟶ pointInduced.obj C := b
    obtain ⟨f, hf⟩ := h.map_surjective r
    exact hn f.val f.property hf
  · intro h
    let C : PointContext := ⟨⟨Bool, Unit, fun _ _ ↦ True⟩⟩
    obtain ⟨hs, hn, he⟩ := pointBond_not_faithful
    let a : C ⟶ C := 𝟙 C
    let b : C ⟶ C := ⟨Bool.not, hs⟩
    have e : pointInduced.map a = pointInduced.map b := he
    exact hn (congrArg (fun m : C ⟶ C ↦ m.val) (pointInduced.map_injective e))

end
end Bundled
end ScaleChecks.Classical
