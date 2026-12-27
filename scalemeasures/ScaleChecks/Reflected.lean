module

public import ScaleChecks.Reductions

/-!
# Reflected extents and normalized maps

An unindexed family of inverse images records the equality kernel of a join map.
We keep the underlying object functions separate from their restrictions to extents.
The target tests quantify over all sources, with the empty join included throughout.
-/
@[expose] public section
noncomputable section
namespace ScaleChecks.Reflected
open CharacterizationsChecks LimitsChecks Lean.Order Lean.Order.PartialOrder
open scoped Std.Internal.Order
universe u v w
variable {L : Type u} {K : Type v} {X : Type w}
variable [Lean.Order.CompleteLattice L] [Lean.Order.CompleteLattice K]
variable {h k : L → K}

/-- Unindexed family of inverse images of principal ideals. -/
def family {A : Type u} (f : A → K) (D : A → Prop) : Prop :=
  ∃ b, ∀ x, D x ↔ f x ⊑ b

/-- Equality of the two kernel relations on the source. -/
def SameKernel (h k : L → K) : Prop := ∀ x y, h x = h y ↔ k x = k y

omit [Lean.Order.CompleteLattice L] in
/-- Precomposition with a surjection neither loses nor creates family equality. -/
theorem pullback_iff {p : X → L} (hp : Function.Surjective p) :
    family (h ∘ p) = family (k ∘ p) ↔ family h = family k := by
  have down (f g : L → K) (e : family (f ∘ p) = family (g ∘ p))
      (D : L → Prop) (hd : family f D) : family g D := by
    obtain ⟨b, hb⟩ := hd
    have test : family (g ∘ p) (D ∘ p) := e ▸
      (show family (f ∘ p) (D ∘ p) from ⟨b, fun x ↦ hb (p x)⟩)
    obtain ⟨c, hc⟩ := test
    refine ⟨c, fun y ↦ ?_⟩
    obtain ⟨x, rfl⟩ := hp y
    exact hc x
  have up (f g : L → K) (e : family f = family g)
      (D : X → Prop) (hd : family (f ∘ p) D) : family (g ∘ p) D := by
    obtain ⟨b, hb⟩ := hd
    have test : family g (fun y ↦ f y ⊑ b) := e ▸
      (show family f (fun y ↦ f y ⊑ b) from ⟨b, fun _ ↦ Iff.rfl⟩)
    obtain ⟨c, hc⟩ := test
    exact ⟨c, fun x ↦ (hb x).trans (hc (p x))⟩
  exact ⟨fun e ↦ funext fun D ↦ propext ⟨down h k e D, down k h e.symm D⟩,
    fun e ↦ funext fun D ↦ propext ⟨up h k e D, up k h e.symm D⟩⟩

omit [Lean.Order.CompleteLattice L] in
/-- All principal ideal tests together separate any two distinct values. -/
theorem family_separates (h : L → K) (x y : L) :
    h x = h y ↔ ∀ D, family h D → (D x ↔ D y) := by
  constructor
  · rintro he D ⟨b, hb⟩
    rw [hb x, hb y, he]
  · intro hh
    have test (b : K) := hh (fun z ↦ h z ⊑ b) ⟨b, fun _ ↦ Iff.rfl⟩
    exact rel_antisymm ((test (h y)).mpr rel_refl) ((test (h x)).mp rel_refl)

/-- For join maps the kernel also determines comparisons within the image. -/
theorem compare_image (hh : PreservesJoins h) (hk : PreservesJoins k)
    (e : SameKernel h k) (x y : L) : h x ⊑ h y ↔ k x ⊑ k y := by
  let s := fun z ↦ z = x ∨ z = y
  have join_test (f : L → K) (hf : PreservesJoins f) : f x ⊑ f y ↔ f (Sup s) = f y := by
    rw [hf]
    constructor
    · intro xy
      refine rel_antisymm (Lean.Order.sup_le _ ?_) (le_sup _ ⟨y, Or.inr rfl, rfl⟩)
      rintro _ ⟨z, hz, rfl⟩
      rcases hz with rfl | rfl
      · exact xy
      · exact rel_refl
    · intro eq
      exact rel_trans (le_sup (image f s) ⟨x, Or.inl rfl, rfl⟩) (eq ▸ rel_refl)
  exact (join_test h hh).trans ((e _ y).trans (join_test k hk).symm)

/-- Restricting a principal test to the image gives a principal test there. -/
theorem threshold (hh : PreservesJoins h) (b : K) (x : L) :
    h x ⊑ b ↔ h x ⊑ h (residual h b) := by
  have adj := preservesJoins_adjunction hh
  exact ⟨fun hx ↦ preservesJoins_mono hh _ _ ((adj _ _).mp hx),
    fun hx ↦ rel_trans hx ((adj _ _).mpr rel_refl)⟩

/-- The kernel criterion for equality of the two reflected families. -/
theorem family_iff_kernel (hh : PreservesJoins h) (hk : PreservesJoins k) :
    family h = family k ↔ SameKernel h k := by
  constructor
  · intro e x y
    rw [family_separates h, family_separates k, e]
  · intro e
    funext D
    apply propext
    constructor
    · rintro ⟨b, hb⟩
      exact ⟨k (residual h b), fun x ↦
        (hb x).trans ((threshold hh b x).trans (compare_image hh hk e x _))⟩
    · rintro ⟨b, hb⟩
      exact ⟨h (residual k b), fun x ↦
        (hb x).trans ((threshold hk b x).trans (compare_image hh hk e x _).symm)⟩

section Contexts
variable {A U B V : Type u} [Lean.Order.CompleteLattice A] [Lean.Order.CompleteLattice U]
variable [Lean.Order.CompleteLattice B] [Lean.Order.CompleteLattice V]
variable {I : Context A U} {J : Context B V} {f g : A → B}

omit [Lean.Order.CompleteLattice A] in
/-- Ordinary target extents in the underlying context give the normalized threshold tests. -/
theorem underlying_family (J : Context B V) (f : A → B) (D : A → Prop) :
    (∃ E : B → Prop, (BondChecks.power J.incidence).c E = E ∧
      ∀ a, D a ↔ E (f a)) ↔ family (normalized J f) D := by
  constructor
  · rintro ⟨E, hc, hd⟩
    obtain ⟨b, hb, he⟩ := (underlying_extent J E).mp hc
    exact ⟨⟨b, hb⟩, fun a ↦ (hd a).trans
      ((he _).trans (normalized_le_iff J f a ⟨b, hb⟩).symm)⟩
  · rintro ⟨b, hb⟩
    exact ⟨fun y ↦ y ⊑ b.val, (underlying_extent J _).mpr
      ⟨b.val, b.property, fun _ ↦ Iff.rfl⟩, fun a ↦ (hb a).trans (normalized_le_iff J f a b)⟩

/-- On exact object carriers, equality of reflected families detects the normalized kernel. -/
theorem scale_kernel (hf : Scale I J f) (hg : Scale I J g)
    {a b : Closed I.c → Closed J.c} (ha : ∀ x, normalized J f x = a (closeObject I x))
    (hb : ∀ x, normalized J g x = b (closeObject I x)) :
    family (normalized J f) = family (normalized J g) ↔ SameKernel a b := by
  have joins (z : A → B) (hz : Scale I J z) (k : Closed I.c → Closed J.c)
      (he : ∀ x, normalized J z x = k (closeObject I x)) : PreservesJoins k := by
    obtain ⟨t, ⟨ht, hte⟩, _⟩ := (factorization I J z).mp hz
    have eq : t = k := by
      funext v
      obtain ⟨x, rfl⟩ := (closure_onto_extents I).2.2 v
      exact (hte x).symm.trans (he x)
    exact eq ▸ ht
  rw [show normalized J f = a ∘ closeObject I from funext ha,
    show normalized J g = b ∘ closeObject I from funext hb]
  exact (pullback_iff (closure_onto_extents I).2.2).trans
    (family_iff_kernel (joins f hf a ha) (joins g hg b hb))

/-- Every tested join map has an exact lift obtained by picking the closed values themselves. -/
theorem lift (I : Context A U) (J : Context B V) (a : Closed I.c → Closed J.c)
    (ha : PreservesJoins a) : ∃ f : A → B, Scale I J f ∧
      ∀ x, normalized J f x = a (closeObject I x) := by
  let f := fun x ↦ (a (closeObject I x)).val
  have he (x) : normalized J f x = a (closeObject I x) := Subtype.ext (a _).property
  refine ⟨f, (factorization I J f).mpr ⟨a, ⟨ha, he⟩, ?_⟩, he⟩
  intro t ht
  funext v
  obtain ⟨x, rfl⟩ := (closure_onto_extents I).2.2 v
  exact (ht.2 x).symm.trans (he x)

end Contexts

/-- A complete lattice has at most two elements iff it has at most one nonbottom value. -/
def AtMostTwo (K : Type v) [Lean.Order.CompleteLattice K] : Prop :=
  ∀ a b : K, a ≠ bottom → b ≠ bottom → a = b

/-- Equivalent two-element bound using an embedding into the truth values. -/
theorem two_bound (K : Type v) [Lean.Order.CompleteLattice K] :
    AtMostTwo K ↔ ∃ t : K → Prop, Function.Injective t := by
  constructor
  · intro h
    refine ⟨fun x ↦ x = bottom, ?_⟩
    intro x y e
    change (x = bottom) = (y = bottom) at e
    by_cases hx : x = bottom
    · exact hx.trans (e.mp hx).symm
    · exact h x y hx (fun hy ↦ hx (e.mpr hy))
  · rintro ⟨t, ht⟩ x y hx hy
    have diff (a : K) (ha : a ≠ bottom) : t a ↔ ¬ t bottom := by
      constructor
      · exact fun p q ↦ ha (ht (propext ⟨fun _ ↦ q, fun _ ↦ p⟩))
      · intro q
        by_contra p
        exact ha (ht (propext ⟨fun b ↦ (p b).elim, fun b ↦ (q b).elim⟩))
    exact ht (propext ((diff x hx).trans (diff y hy).symm))

/-- A join map taking one prescribed value off the bottom. -/
def step (a : K) (x : L) : K := by
  classical
  exact if x = bottom then bottom else a

/-- The step map is left adjoint to a map taking only top and bottom as values. -/
theorem step_joins (L : Type u) [Lean.Order.CompleteLattice L] (a : K) :
    PreservesJoins (step a : L → K) := by
  classical
  let r := fun b : K ↦ if a ⊑ b then Sup (fun _ : L ↦ True) else bottom
  apply adjunction_preservesJoins (h := r)
  intro x b
  by_cases hx : x = bottom
  · subst x
    rw [step, ite_eq_left rfl]
    exact ⟨fun _ ↦ bottom_le _, fun _ ↦ bottom_le _⟩
  rw [step, ite_eq_right hx]
  by_cases ha : a ⊑ b
  · rw [show r b = Sup (fun _ : L ↦ True) from ite_eq_left ha]
    exact ⟨fun _ ↦ le_sup _ trivial, fun _ ↦ ha⟩
  rw [show r b = bottom from ite_eq_right ha]
  exact ⟨fun h ↦ (ha h).elim, fun h ↦ (hx (rel_antisymm h (bottom_le _))).elim⟩

/-- Changing the nonbottom value of the step map cannot change the reflected family. -/
theorem step_family (L : Type u) [Lean.Order.CompleteLattice L] {a b : K}
    (ha : a ≠ bottom) (hb : b ≠ bottom) :
    family (step a : L → K) = family (step b : L → K) := by
  classical
  apply (family_iff_kernel (step_joins L a) (step_joins L b)).mpr
  intro x y
  by_cases hx : x = bottom <;> by_cases hy : y = bottom <;>
    simp [step, hx, hy, ha, hb, Ne.symm ha, Ne.symm hb]

/-- All normalized maps into a fixed target from a fixed source. -/
def Determines (L : Type u) (K : Type v) [Lean.Order.CompleteLattice L]
    [Lean.Order.CompleteLattice K] : Prop :=
  ∀ h k : L → K, PreservesJoins h → PreservesJoins k → family h = family k → h = k

/-- For a nontrivial source the target must have at most two elements. -/
theorem determines_iff (L : Type u) (K : Type v) [Lean.Order.CompleteLattice L]
    [Lean.Order.CompleteLattice K] :
    Determines L K ↔ Subsingleton L ∨ AtMostTwo K := by
  classical
  constructor
  · intro d
    by_cases trivialSource : Subsingleton L
    · exact Or.inl trivialSource
    right
    intro a b ha hb
    have e := d _ _ (step_joins L a) (step_joins L b) (step_family L ha hb)
    by_contra ne
    apply trivialSource
    have all (x : L) : x = bottom := by
      by_contra hx
      have eq := congrFun e x
      rw [step, step, ite_eq_right hx, ite_eq_right hx] at eq
      exact ne eq
    exact ⟨fun x y ↦ (all x).trans (all y).symm⟩
  · intro bound h k hh hk e
    funext x
    rcases bound with trivialSource | small
    · rw [Subsingleton.elim x bottom, preserves_bottom hh, preserves_bottom hk]
    have test := (family_iff_kernel hh hk).mp e x bottom
    rw [preserves_bottom hh, preserves_bottom hk] at test
    by_cases hx : h x = bottom
    · exact hx.trans (test.mp hx).symm
    · exact small _ _ hx (fun hy ↦ hx (test.mpr hy))

/-- The two-element source suffices to witness every failure of the target test. -/
theorem two_chain_test (K : Type v) [Lean.Order.CompleteLattice K] :
    Determines Coproduct.Bit.{u} K ↔ AtMostTwo K := by
  have nt : ¬ Subsingleton Coproduct.Bit.{u} := by
    intro h
    have e := h.elim (fun _ ↦ True) (fun _ ↦ False)
    exact (congrFun e PUnit.unit).mp trivial
  rw [determines_iff, or_iff_right nt]

/-- The fixed-target criterion over every complete lattice in a common universe. -/
theorem target_test (K : Type v) [Lean.Order.CompleteLattice K] :
    (∀ (S : Type u) [Lean.Order.CompleteLattice S], Determines S K) ↔ AtMostTwo K := by
  refine ⟨fun d ↦ (two_chain_test K).mp (d Coproduct.Bit.{u}), ?_⟩
  intro small S _
  exact (determines_iff S K).mpr (Or.inr small)


/-- The residual gives a canonical inverse on the image, up to the kernel of h. -/
theorem image_section (hh : PreservesJoins h) (x : L) : h (residual h (h x)) = h x :=
  rel_antisymm ((preservesJoins_adjunction hh _ _).mpr rel_refl)
    ((threshold hh (h x) x).mp rel_refl)

/-- The image correspondence sends h x to k x. -/
theorem image_map (hh : PreservesJoins h) (e : SameKernel h k) (x : L) :
    (k ∘ residual h) (h x) = k x := (e _ _).mp (image_section hh x)

/-- On the images, the correspondence is onto and preserves and reflects order. -/
theorem image_correspondence (hh : PreservesJoins h) (hk : PreservesJoins k)
    (e : SameKernel h k) :
    (∀ x, (k ∘ residual h) (h x) = k x) ∧
    (∀ x y, h x ⊑ h y ↔ (k ∘ residual h) (h x) ⊑ (k ∘ residual h) (h y)) ∧
    (∀ x, (h ∘ residual k) ((k ∘ residual h) (h x)) = h x) ∧
    (∀ x, (k ∘ residual h) ((h ∘ residual k) (k x)) = k x) := by
  have forward := image_map hh e
  have backward := image_map hk (show SameKernel k h from fun x y ↦ (e x y).symm)
  refine ⟨forward, fun x y ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [forward, forward]
    exact compare_image hh hk e x y
  · rw [forward, backward]
  · rw [backward, forward]

/-- Order automorphisms of the fixed complete target lattice. -/
def Automorphism (a : K → K) : Prop :=
  Function.Bijective a ∧ ∀ u v, u ⊑ v ↔ a u ⊑ a v

/-- A surjective image correspondence is an automorphism of the target. -/
theorem image_automorphism (hh : PreservesJoins h) (hk : PreservesJoins k)
    (sh : Function.Surjective h) (sk : Function.Surjective k) (e : SameKernel h k) :
    Automorphism (k ∘ residual h) := by
  obtain ⟨forward, compare, backward, _⟩ := image_correspondence hh hk e
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro a b eq
    obtain ⟨x, rfl⟩ := sh a
    obtain ⟨y, rfl⟩ := sh b
    exact (backward x).symm.trans ((congrArg (h ∘ residual k) eq).trans (backward y))
  · intro b
    obtain ⟨x, rfl⟩ := sk b
    exact ⟨h x, forward x⟩
  · intro a b
    obtain ⟨x, rfl⟩ := sh a
    obtain ⟨y, rfl⟩ := sh b
    exact compare x y

/-- Order automorphisms preserve arbitrary joins. -/
theorem auto_joins {a : K → K} (ha : Automorphism a) : PreservesJoins a := by
  apply adjunction_preservesJoins (h := Function.surjInv ha.1.2)
  intro x y
  have eq := ha.2 x (Function.surjInv ha.1.2 y)
  rw [Function.surjInv_eq ha.1.2 y] at eq
  exact eq.symm

/-- Over all sources, surjective normalized maps are determined precisely for rigid targets. -/
theorem rigid_iff (K : Type v) [Lean.Order.CompleteLattice K] :
    (∀ (S : Type v) [Lean.Order.CompleteLattice S] (a b : S → K),
      PreservesJoins a → PreservesJoins b → Function.Surjective a → Function.Surjective b →
      family a = family b → a = b) ↔
    ∀ c : K → K, Automorphism c → c = id := by
  constructor
  · intro d c hc
    have hi : PreservesJoins (id : K → K) :=
      adjunction_preservesJoins (h := id) (fun _ _ ↦ Iff.rfl)
    refine d K c id (auto_joins hc) hi hc.1.2 Function.surjective_id ?_
    exact (family_iff_kernel (auto_joins hc) hi).mpr
      (fun _ _ ↦ ⟨fun he ↦ hc.1.1 he, congrArg c⟩)
  · intro rigid S _ a b ha hb sa sb test
    have e := (family_iff_kernel ha hb).mp test
    have eq := rigid _ (image_automorphism ha hb sa sb e)
    funext x
    exact (congrFun eq (a x)).symm.trans (image_map ha e x)


/-- The two tests in the counterexample are the full source and the singleton bottom. -/
theorem step_tests {a : K} (ha : a ≠ bottom) (D : L → Prop) :
    family (step a : L → K) D ↔ (∀ x, D x) ∨ (∀ x, D x ↔ x = bottom) := by
  classical
  have low (b : K) : step a (bottom : L) ⊑ b := by
    rw [step, ite_eq_left rfl]
    exact bottom_le b
  constructor
  · rintro ⟨b, hb⟩
    by_cases he : a ⊑ b
    · left
      intro x
      apply (hb x).mpr
      by_cases hx : x = bottom
      · exact hx.symm ▸ low b
      · rw [step, ite_eq_right hx]
        exact he
    · right
      intro x
      rw [hb]
      refine ⟨fun h ↦ ?_, fun hx ↦ hx.symm ▸ low b⟩
      by_contra ne
      rw [step, ite_eq_right ne] at h
      exact he h
  · rintro (all | bot)
    · refine ⟨a, fun x ↦ ⟨fun _ ↦ ?_, fun _ ↦ all x⟩⟩
      by_cases hx : x = bottom
      · exact hx.symm ▸ low a
      · rw [step, ite_eq_right hx]
    · refine ⟨bottom, fun x ↦ (bot x).trans ⟨fun hx ↦ hx.symm ▸ low bottom, fun h ↦ ?_⟩⟩
      by_contra ne
      rw [step, ite_eq_right ne] at h
      exact ha (rel_antisymm h (bottom_le _))

section Exact
variable {A U B V : Type u} [Lean.Order.CompleteLattice A] [Lean.Order.CompleteLattice U]
variable [Lean.Order.CompleteLattice B] [Lean.Order.CompleteLattice V]

/-- Recovery from reflected families for one pair of contexts, with an optional
surjectivity requirement on the induced maps between extent lattices. -/
def Recovers (I : Context A U) (J : Context B V) (ontoOnly : Prop) : Prop :=
  ∀ f g : A → B, Scale I J f → Scale I J g →
    (ontoOnly → Function.Surjective (normalized J f)) →
    (ontoOnly → Function.Surjective (normalized J g)) →
    family (normalized J f) = family (normalized J g) → normalized J f = normalized J g

/-- A surjective source closure allows both surjectivity and equality to be tested on extents. -/
theorem recovers_iff (I : Context A U) (J : Context B V) (ontoOnly : Prop) :
    Recovers I J ontoOnly ↔
      ∀ a b : Closed I.c → Closed J.c, PreservesJoins a → PreservesJoins b →
        (ontoOnly → Function.Surjective a) → (ontoOnly → Function.Surjective b) →
        family a = family b → a = b := by
  have sp := (closure_onto_extents I).2.2
  have onto (a : Closed I.c → Closed J.c) :
      Function.Surjective (a ∘ closeObject I) ↔ Function.Surjective a :=
    ⟨fun he y ↦ by obtain ⟨x, hx⟩ := he y; exact ⟨_, hx⟩, fun he ↦ he.comp sp⟩
  constructor
  · intro d a b ha hb sa sb test
    obtain ⟨f, hf, he⟩ := lift I J a ha
    obtain ⟨g, hg, ke⟩ := lift I J b hb
    have e := d f g hf hg
    rw [show normalized J f = a ∘ closeObject I from funext he,
      show normalized J g = b ∘ closeObject I from funext ke, onto, onto, pullback_iff sp] at e
    funext x
    obtain ⟨y, rfl⟩ := sp x
    exact congrFun (e sa sb test) y
  · intro d f g hf hg
    obtain ⟨a, ⟨ha, he⟩, _⟩ := (factorization I J f).mp hf
    obtain ⟨b, ⟨hb, ke⟩, _⟩ := (factorization I J g).mp hg
    rw [show normalized J f = a ∘ closeObject I from funext he,
      show normalized J g = b ∘ closeObject I from funext ke, onto, onto, pullback_iff sp]
    intro sa sb test
    rw [d a b ha hb sa sb test]

/-- The exact fixed-source and fixed-target classification. -/
theorem exact_criterion (I : Context A U) (J : Context B V) :
    Recovers I J False ↔ Subsingleton (Closed I.c) ∨ AtMostTwo (Closed J.c) := by
  rw [recovers_iff, ← determines_iff]
  exact ⟨fun d a b ha hb ↦ d a b ha hb False.elim False.elim,
    fun d a b ha hb _ _ ↦ d a b ha hb⟩

/-- It suffices to test exact scales on the two-point concept context. -/
theorem exact_targets (J : Context B V) :
    (∀ (S T : Type u) [Lean.Order.CompleteLattice S] [Lean.Order.CompleteLattice T]
      (I : Context S T), Recovers I J False) ↔ AtMostTwo (Closed J.c) := by
  constructor
  · intro d
    have h := (exact_criterion Coproduct.separated J).mp
      (d _ _ Coproduct.separated)
    apply h.resolve_left
    intro trivialSource
    let lo : Closed Coproduct.separated.{u}.c := ⟨fun _ ↦ False, Coproduct.separated_c _⟩
    let hi : Closed Coproduct.separated.{u}.c := ⟨fun _ ↦ True, Coproduct.separated_c _⟩
    exact (congrFun (congrArg Subtype.val (trivialSource.elim hi lo)) PUnit.unit).mp trivial
  · intro bound S T _ _ I
    exact (exact_criterion I J).mpr (Or.inr bound)

/-- The exact surjective criterion. Necessity only needs the target as its own source. -/
theorem exact_rigid (J : Context B V) :
    (∀ (S T : Type u) [Lean.Order.CompleteLattice S] [Lean.Order.CompleteLattice T]
      (I : Context S T), Recovers I J True) ↔
    ∀ c : Closed J.c → Closed J.c, Automorphism c → c = id := by
  constructor
  · intro d c hc
    have hi : PreservesJoins (id : Closed J.c → Closed J.c) :=
      adjunction_preservesJoins (h := id) (fun _ _ ↦ Iff.rfl)
    refine (recovers_iff J J True).mp (d _ _ J) c id (auto_joins hc) hi
      (fun _ ↦ hc.1.2) (fun _ ↦ Function.surjective_id) ?_
    exact (family_iff_kernel (auto_joins hc) hi).mpr
      (fun _ _ ↦ ⟨fun he ↦ hc.1.1 he, congrArg c⟩)
  · intro rigid S T _ _ I
    apply (recovers_iff I J True).mpr
    intro a b ha hb sa sb
    exact (rigid_iff _).mpr rigid _ a b ha hb (sa trivial) (sb trivial)

end Exact
open BondChecks BondChecks.Three

/-- Three points already separate the unrestricted and surjective recovery questions. -/
theorem three_tests :
    ¬ Determines Coproduct.Bit.{0} Three ∧
      ∀ a : Three → Three, Automorphism a → a = id := by
  constructor
  · rw [two_chain_test]
    intro h
    obtain ⟨f, inj⟩ := (two_bound _).mp h
    have u : f mid ≠ f lo := fun e ↦ (by decide : mid ≠ lo) (inj e)
    have v : f hi ≠ f lo := fun e ↦ (by decide : hi ≠ lo) (inj e)
    have eq : f mid = f hi := by
      have neq (p q : Prop) (d : p ≠ q) : p ↔ ¬ q :=
        ⟨fun hp hq ↦ d (propext ⟨fun _ ↦ hq, fun _ ↦ hp⟩), fun hn ↦ by
          by_contra h
          exact d (propext ⟨fun hp ↦ (h hp).elim, fun hq ↦ (hn hq).elim⟩)⟩
      exact propext ((neq _ _ u).trans (neq _ _ v).symm)
    exact (by decide : mid ≠ hi) (inj eq)
  · intro a ha
    have l : a lo = lo := by
      obtain ⟨t, e⟩ := ha.1.2 lo
      apply rel_antisymm _ (by cases a lo <;> trivial)
      exact e ▸ (ha.2 lo t).mp (by cases t <;> trivial)
    have h : a hi = hi := by
      obtain ⟨t, e⟩ := ha.1.2 hi
      apply rel_antisymm (by cases a hi <;> trivial)
      exact e ▸ (ha.2 t hi).mp (by cases t <;> trivial)
    funext x
    cases x with
    | lo => exact l
    | hi => exact h
    | mid =>
      cases e : a mid with
      | lo => exact False.elim ((by decide : mid ≠ lo) (ha.1.1 (e.trans l.symm)))
      | mid => rfl
      | hi => exact False.elim ((by decide : mid ≠ hi) (ha.1.1 (e.trans h.symm)))

end ScaleChecks.Reflected
