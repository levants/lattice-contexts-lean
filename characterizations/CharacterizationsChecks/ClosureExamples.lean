module

public import CharacterizationsChecks.MathlibTopology
public import Mathlib.Order.Preorder.Finite

/-! # Pareto frontiers and companions of relational direct image (Sections 5.2 and 5.3) -/

@[expose] public section

open scoped Std.Internal.Order

namespace CharacterizationsChecks

/-- Apply a map of sets to their membership predicates. -/
abbrev onPredicates {X Y : Type*} (f : Set X → Set Y) (A : X → Prop) : Y → Prop :=
  (· ∈ f (Set.ofPred A))

end CharacterizationsChecks

namespace CharacterizationsChecks.Pareto

variable {P : Type*} [PartialOrder P]

/-- Downward closure, as a closure space on the entire powerset. -/
def downSpace (P : Type*) [PartialOrder P] : ClosureSpace (P → Prop) where
  c A x := ∃ y, A y ∧ x ≤ y
  laws := {
    extensive := fun _ x hx ↦ ⟨x, hx, le_rfl⟩
    mono := fun _ _ h _ ⟨y, hy, hxy⟩ ↦ ⟨y, h y hy, hxy⟩
    idem := fun _ ↦ funext fun x ↦ propext
      ⟨fun ⟨_, ⟨z, hz, hyz⟩, hxy⟩ ↦ ⟨z, hz, hxy.trans hyz⟩,
       fun hx ↦ ⟨x, hx, le_rfl⟩⟩ }

/-- Downward closure in set notation. -/
abbrev downSet (A : Set P) : Set P := Set.ofPred ((downSpace P).c (· ∈ A))

/-- Keep precisely the maximal members of the input. -/
def frontier (A : Set P) : Set P := {x | Maximal (· ∈ A) x}

theorem down_frontier [Finite P] (A : Set P) :
    downSet (frontier A) = downSet A := by
  ext x
  constructor
  · exact fun ⟨y, hy, hxy⟩ ↦ ⟨y, hy.1, hxy⟩
  · rintro ⟨y, hy, hxy⟩
    obtain ⟨z, hyz, hz⟩ := A.toFinite.exists_le_maximal hy
    exact ⟨z, hz, hxy.trans hyz⟩

/-- Discarding dominated elements preserves incidence with every lower set. -/
theorem frontier_infomorphism [Finite P] :
    IsInfomorphism (downSpace P).theta (downSpace P).theta (onPredicates frontier) id := by
  intro A D
  symm
  change (∀ x, x ∈ frontier (Set.ofPred A) → D.val.val x) ↔ (∀ x, A x → D.val.val x)
  constructor
  · intro h x hx
    obtain ⟨y, hxy, hy⟩ := (Set.ofPred A).toFinite.exists_le_maximal hx
    have hd : (downSpace P).c D.val.val x := ⟨y, h y hy, hxy⟩
    rwa [D.val.property] at hd
  · exact fun h x hx ↦ h x hx.1

theorem frontier_closed_action [Finite P] (D : Closed (downSpace P).c) :
    (downSpace P).theta.c (onPredicates frontier D.val) = D.val :=
  ((downSpace P).theta_c _).trans
    ((congrArg Set.Mem (down_frontier (Set.ofPred D.val))).trans D.property)

theorem frontier_not_monotone {a b : P} (hab : a < b) :
    ¬ Monotone (frontier (P := P)) := by
  intro h
  have ha : a ∈ frontier ({a} : Set P) :=
    ⟨rfl, fun x hx _ ↦ le_of_eq (Set.mem_singleton_iff.mp hx)⟩
  have he := h (show ({a} : Set P) ⊆ {a,b} by simp) ha
  exact hab.not_ge (he.2 (y := b) (by simp) hab.le)

variable {Q : Type*} [PartialOrder Q]

/-- Take the input frontier, apply a point map, then take the output frontier. -/
def frontierImage (t : P → Q) (A : Set P) : Set Q := frontier (t '' frontier A)

private theorem frontier_down (A : Set P) : frontier (downSet A) = frontier A := by
  ext x
  constructor
  · rintro ⟨⟨y, hy, hxy⟩, hmax⟩
    have he := le_antisymm hxy (hmax (y := y) ⟨y, hy, le_rfl⟩ hxy)
    subst y
    exact ⟨hy, fun z hz hxz ↦ hmax (y := z) ⟨z, hz, le_rfl⟩ hxz⟩
  · rintro ⟨hx, hmax⟩
    exact ⟨⟨x, hx, le_rfl⟩, fun _ ⟨z, hz, hyz⟩ hxy ↦ hyz.trans (hmax hz (hxy.trans hyz))⟩

private theorem frontier_singleton (a : P) : frontier ({a} : Set P) = {a} := by
  ext x
  constructor
  · exact fun h ↦ h.1
  · rintro rfl
    exact ⟨rfl, fun y hy _ ↦ le_of_eq (Set.mem_singleton_iff.mp hy)⟩

private theorem frontier_pair {a b : P} (h : a ≤ b) :
    frontier ({a, b} : Set P) = {b} := by
  have hle : ∀ x ∈ ({a, b} : Set P), x ≤ b := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | rfl
    · exact h
    · exact le_rfl
  ext x
  constructor
  · intro hx
    have hxb := hle x hx.1
    exact le_antisymm hxb (hx.2 (y := b) (by simp) hxb)
  · rintro rfl
    exact ⟨by simp, fun _ hy _ ↦ hle _ hy⟩

/-- Discarding dominated inputs preserves all final frontiers exactly for monotone point maps. -/
theorem frontierImage_eq_iff [Finite P] [Finite Q] (t : P → Q) :
    (∀ A : Set P, frontierImage t A = frontier (t '' A)) ↔ Monotone t := by
  constructor
  · intro he a b hab
    have h := congrArg downSet (he {a, b})
    simp only [frontierImage, down_frontier, frontier_pair hab, Set.image_singleton] at h
    have hb : t a ∈ downSet (t '' ({a,b} : Set P)) := ⟨t a, ⟨a, by simp, rfl⟩, le_rfl⟩
    rw [← h] at hb
    obtain ⟨y, rfl, hle⟩ := hb
    exact hle
  · intro ht A
    have he : downSet (t '' frontier A) = downSet (t '' A) := by
      ext q
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
        exact ⟨t x, ⟨x, hx.1, rfl⟩, h⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
        obtain ⟨y, hxy, hy⟩ := A.toFinite.exists_le_maximal hx
        exact ⟨t y, ⟨y, hy, rfl⟩, h.trans (ht hxy)⟩
    simpa only [frontierImage, frontier_down] using congrArg frontier he

/-- Incidence on singletons forces the inverse image on every lower-set attribute. -/
theorem frontierImage_companion_value (t : P → Q) {g}
    (hg : IsInfomorphism (downSpace P).theta (downSpace Q).theta (onPredicates (frontierImage t)) g)
    (D : (downSpace Q).Attrs) : (g D).val.val = (· ∈ t ⁻¹' Set.ofPred D.val.val) := by
  ext x
  have h := hg (· ∈ ({x} : Set P)) D
  change ({x} : Set P) ⊆ Set.ofPred (g D).val.val ↔ frontierImage t {x} ⊆ Set.ofPred D.val.val at h
  simp only [frontierImage, frontier_singleton, Set.image_singleton] at h
  constructor
  · intro hx
    exact h.mp (fun _ he ↦ (Set.mem_singleton_iff.mp he).symm ▸ hx) rfl
  · intro hx
    exact h.mpr (fun _ he ↦ (Set.mem_singleton_iff.mp he).symm ▸ hx) rfl

/-- A companion of the frontier-image map exists exactly for monotone point maps. -/
theorem frontierImage_completion_iff [Finite P] [Finite Q] (t : P → Q) :
    (∃ g, IsInfomorphism (downSpace P).theta (downSpace Q).theta
      (onPredicates (frontierImage t)) g) ↔
      Monotone t := by
  constructor
  · rintro ⟨g, hg⟩ a b hab
    let D : (downSpace Q).Attrs := ⟨⟨fun q ↦ q ≤ t b, by
      funext q
      apply propext
      exact ⟨fun ⟨_, hz, hqz⟩ ↦ hqz.trans hz, fun hq ↦ ⟨q, hq, le_rfl⟩⟩⟩⟩
    have he := frontierImage_companion_value t hg D
    have hb : (g D).val.val b := by rw [he]; exact le_rfl
    have ha : (downSpace P).c (g D).val.val a := ⟨b, hb, hab⟩
    rw [(g D).val.property, he] at ha
    exact ha
  · intro ht
    let g (D : (downSpace Q).Attrs) : (downSpace P).Attrs :=
      ⟨⟨fun x ↦ D.val.val (t x), by
        funext x
        apply propext
        constructor
        · rintro ⟨y, hy, hxy⟩
          have hx : (downSpace Q).c D.val.val (t x) := ⟨t y, hy, ht hxy⟩
          rwa [D.val.property] at hx
        · exact fun hx ↦ ⟨x, hx, le_rfl⟩⟩⟩
    refine ⟨g, ?_⟩
    intro A D
    change (Set.ofPred A ⊆ t ⁻¹' (Set.ofPred D.val.val)) ↔
      frontierImage t (Set.ofPred A) ⊆ (Set.ofPred D.val.val)
    let B := t '' Set.ofPred A
    have hB : frontierImage t (Set.ofPred A) = frontier B :=
      (frontierImage_eq_iff t).mpr ht (Set.ofPred A)
    calc
      _ ↔ B ⊆ Set.ofPred D.val.val := Set.image_subset_iff.symm
      _ ↔ frontier B ⊆ Set.ofPred D.val.val := frontier_infomorphism (· ∈ B) D
      _ ↔ _ := Iff.of_eq (congrArg (fun S : Set Q ↦ S ⊆ Set.ofPred D.val.val) hB.symm)

/-- When it exists, the inverse-image companion on lower sets is unique. -/
theorem frontierImage_unique_companion_iff [Finite P] [Finite Q] (t : P → Q) :
    (∃! g, IsInfomorphism (downSpace P).theta (downSpace Q).theta
      (onPredicates (frontierImage t)) g) ↔
      Monotone t := by
  constructor
  · exact fun h ↦ (frontierImage_completion_iff t).mp h.exists
  · intro ht
    obtain ⟨g, hg⟩ := (frontierImage_completion_iff t).mpr ht
    exact ⟨g, hg, fun _ hk ↦ ClosureSpace.theta_companion_unique _ _ hk hg⟩

end CharacterizationsChecks.Pareto

namespace CharacterizationsChecks.MathlibTopology

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- Existential direct image and its universal inverse on subsets. -/
def relImage (R : M → N → Prop) (A : Set M) : Set N := {y | ∃ x ∈ A, R x y}

def relBox (R : M → N → Prop) (D : Set N) : Set M := {x | ∀ y, R x y → y ∈ D}

omit [TopologicalSpace M] [TopologicalSpace N] in
theorem relImage_subset_iff (R : M → N → Prop) (A : Set M) (D : Set N) :
    relImage R A ⊆ D ↔ A ⊆ relBox R D :=
  ⟨fun h x hx _ hxy ↦ h ⟨x, hx, hxy⟩, fun h _ ⟨_, hx, hxy⟩ ↦ h hx _ hxy⟩

/-- Every companion, on each closed attribute, is the universal inverse of the relation. -/
theorem rel_companion_value {R : M → N → Prop} {g} (hg : IsInfomorphism
    (topologicalClosure M).theta (topologicalClosure N).theta (onPredicates (relImage R)) g)
    (D : (topologicalClosure N).Attrs) : (g D).val.val = (· ∈ relBox R (Set.ofPred D.val.val)) := by
  ext x
  have h := (hg (· ∈ ({x} : Set M)) D).trans (relImage_subset_iff R {x} (Set.ofPred D.val.val))
  constructor
  · intro hx
    exact h.mp (fun _ he ↦ (Set.mem_singleton_iff.mp he).symm ▸ hx) rfl
  · intro hx
    exact h.mpr (fun _ he ↦ (Set.mem_singleton_iff.mp he).symm ▸ hx) x rfl

/-- Lower semicontinuity, stated on open hit sets, including relations with empty fibers. -/
def LowerSemicontinuousRel (R : M → N → Prop) : Prop :=
  ∀ O : Set N, IsOpen O → IsOpen {x | ∃ y ∈ O, R x y}

omit [TopologicalSpace M] [TopologicalSpace N] in
private theorem hit_compl (R : M → N → Prop) (D : Set N) :
    {x | ∃ y ∈ Dᶜ, R x y} = (relBox R D)ᶜ := by
  classical
  ext x
  change (∃ y, y ∉ D ∧ R x y) ↔ ¬ ∀ y, R x y → y ∈ D
  constructor
  · exact fun ⟨y, hy, hxy⟩ h ↦ hy (h y hxy)
  · intro h
    by_contra hn
    exact h (fun y hxy ↦ by by_contra hy; exact hn ⟨y, hy, hxy⟩)

theorem relImage_completion_iff (R : M → N → Prop) :
    (∃! g, IsInfomorphism (topologicalClosure M).theta (topologicalClosure N).theta
      (onPredicates (relImage R)) g) ↔ LowerSemicontinuousRel R := by
  constructor
  · rintro ⟨g, hg, -⟩ O hO
    let D : (topologicalClosure N).Attrs :=
      ⟨⟨(· ∈ Oᶜ), congrArg Set.Mem hO.isClosed_compl.closure_eq⟩⟩
    have hc := attribute_isClosed (g D)
    rw [rel_companion_value hg D] at hc
    have he := hit_compl R Oᶜ
    rw [compl_compl] at he
    rw [he]
    exact hc.isOpen_compl
  · intro h
    have hc (D : (topologicalClosure N).Attrs) : IsClosed (relBox R (Set.ofPred D.val.val)) := by
      have ho := h _ (attribute_isClosed D).isOpen_compl
      rw [hit_compl R (Set.ofPred D.val.val)] at ho
      exact isOpen_compl_iff.mp ho
    let g (D : (topologicalClosure N).Attrs) : (topologicalClosure M).Attrs :=
      ⟨⟨(· ∈ relBox R (Set.ofPred D.val.val)), congrArg Set.Mem (hc D).closure_eq⟩⟩
    exact ⟨g, fun A D ↦ (relImage_subset_iff R (Set.ofPred A) (Set.ofPred D.val.val)).symm,
      fun _ hk ↦ funext fun D ↦ Dual.ext (Subtype.ext (rel_companion_value hk D))⟩

theorem relImage_admits_companion_iff (R : M → N → Prop) :
    (∃ g, IsInfomorphism (topologicalClosure M).theta (topologicalClosure N).theta
      (onPredicates (relImage R)) g) ↔ LowerSemicontinuousRel R := by
  constructor
  · rintro ⟨g, hg⟩
    exact (relImage_completion_iff R).mp
      ⟨g, hg, fun _ hk ↦ ClosureSpace.theta_companion_unique _ _ hk hg⟩
  · exact fun h ↦ ((relImage_completion_iff R).mpr h).exists

end CharacterizationsChecks.MathlibTopology
