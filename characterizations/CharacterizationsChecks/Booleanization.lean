module

public import CharacterizationsChecks.Biframe

/-! # Completion for disjointness and the Booleanization comparison in Section 2 -/

@[expose] public section

namespace CharacterizationsChecks.Booleanization

open scoped CharacterizationsChecks.Biframe

variable {L M : Type*} [Order.Frame L] [Order.Frame M]

/-- The two pseudocomplements form the disjointness polarity on a frame. -/
noncomputable def polarity (L : Type*) [Order.Frame L] : Context L L :=
  Context.ofGalois (fun x : L ↦ xᶜ) (fun y : L ↦ yᶜ)
    (fun _ _ ↦ le_compl_iff_disjoint_left.trans le_compl_iff_disjoint_right.symm)

theorem incidence (x y : L) : (polarity L).incidence x y ↔ Disjoint x y :=
  le_compl_iff_disjoint_right

theorem closure_eq (x : L) : (polarity L).c x = xᶜᶜ := by
  change (polarity L).G ((polarity L).F x) = _
  rw [polarity, Context.ofGalois_F, Context.ofGalois_G]

/-- The supremum computed through the local order interface is the frame supremum. -/
theorem sup_eq (S : L → Prop) : Sup S = sSup (Set.ofPred S) :=
  le_antisymm (Lean.Order.sup_le S (fun _ h ↦ le_sSup h))
    (sSup_le (fun _ h ↦ Lean.Order.le_sup S h))

/-- Specializing the paper's completion criterion to a frame homomorphism gives weak openness. -/
theorem frameHom_completion_iff (f : FrameHom L M) :
    (∃ g, IsInfomorphism (polarity L) (polarity M) f g) ↔ ∀ x, f (xᶜᶜ) ≤ (f x)ᶜᶜ := by
  constructor
  · rintro ⟨g, hg⟩ x
    rw [← closure_eq x, ← closure_eq (f x)]
    exact infomorphism_continuous hg x
  · intro h
    have joins : PreservesJoins (f : L → M) := by
      intro S
      rw [sup_eq, sup_eq, map_sSup]
      rfl
    apply Exists.intro _ (join_completion (I := polarity L) (J := polarity M) joins ?_).1
    intro x
    change f ((polarity L).c x) ≤ (polarity M).c (f x)
    simpa only [closure_eq] using h x

/-- For a frame homomorphism, its normalized values also preserve binary meets and top. -/
theorem frameHom_regular_meets (f : FrameHom L M) :
    (∀ x y, (f (x ⊓ y))ᶜᶜ = (f x)ᶜᶜ ⊓ (f y)ᶜᶜ) ∧ (f ⊤)ᶜᶜ = ⊤ := by
  simp [map_inf, compl_compl_inf_distrib]

/-- Regularization of an arbitrary function factors precisely when there is a companion. -/
theorem regular_factorization_iff (f : L → M) :
    (∃ g, IsInfomorphism (polarity L) (polarity M) f g) ↔
      ∃! H : (polarity L).Extent → (polarity M).Extent,
        PreservesJoins H ∧ ∀ a, (polarity M).closeExtent (f a) = H ((polarity L).closeExtent a) :=
  context_factorization_iff _ _ _

/-- The Booleanization square with a frame-homomorphic lower arrow. The last two laws
test finite meets on regularizations, which exhaust the regular elements. -/
def FrameFactor (f : L → M) (H : (polarity L).Extent → (polarity M).Extent) : Prop :=
  PreservesJoins H ∧ (∀ x, (polarity M).closeExtent (f x) = H ((polarity L).closeExtent x)) ∧
    (H ((polarity L).closeExtent ⊤)).val = ⊤ ∧
    ∀ x y, (H ((polarity L).closeExtent (x ⊓ y))).val =
      (H ((polarity L).closeExtent x)).val ⊓ (H ((polarity L).closeExtent y)).val

/-- Relative to arbitrary-join factorization, Booleanization asks exactly for normalized
top and binary-meet preservation. No order hypothesis is imposed on the prescribed function. -/
theorem frameFactor_iff (f : L → M) :
    (∃! H, FrameFactor f H) ↔
      (∃ g, IsInfomorphism (polarity L) (polarity M) f g) ∧
      (f ⊤)ᶜᶜ = ⊤ ∧ ∀ x y, (f (x ⊓ y))ᶜᶜ = (f x)ᶜᶜ ⊓ (f y)ᶜᶜ := by
  constructor
  · rintro ⟨H, ⟨joins, eqn, htop, hinf⟩, _⟩
    have unique : ∀ K : (polarity L).Extent → (polarity M).Extent,
        (∀ x, (polarity M).closeExtent (f x) = K ((polarity L).closeExtent x)) → K = H := by
      intro K hk
      funext x
      have hx : (polarity L).closeExtent x.val = x := Subtype.ext x.property
      rw [← hx, ← hk, eqn]
    refine ⟨(regular_factorization_iff f).mpr ⟨H, ⟨joins, eqn⟩, fun K h ↦ unique K h.2⟩, ?_⟩
    have hv (x : L) : (H ((polarity L).closeExtent x)).val = (f x)ᶜᶜ :=
      (congrArg Subtype.val (eqn x).symm).trans (closure_eq _)
    exact ⟨(hv ⊤).symm.trans htop, fun x y ↦ by simpa only [hv] using hinf x y⟩
  · rintro ⟨comp, htop, hinf⟩
    obtain ⟨H, ⟨joins, eqn⟩, unique⟩ := (regular_factorization_iff f).mp comp
    have hv (x : L) : (H ((polarity L).closeExtent x)).val = (f x)ᶜᶜ :=
      (congrArg Subtype.val (eqn x).symm).trans (closure_eq _)
    refine ⟨H, ⟨joins, eqn, (hv ⊤).trans htop, fun x y ↦ ?_⟩, ?_⟩
    · simpa only [hv] using hinf x y
    · exact fun K h ↦ unique K ⟨h.1, h.2.1⟩

/-- The Booleanization square for frame homomorphisms (Banaschewski and Pultr, §1.1). -/
theorem weakly_open_iff_frameFactor (f : FrameHom L M) :
    (∀ x, f (xᶜᶜ) ≤ (f x)ᶜᶜ) ↔ ∃! H, FrameFactor (f : L → M) H := by
  rw [frameFactor_iff, frameHom_completion_iff]
  exact ⟨fun h ↦ ⟨h, (frameHom_regular_meets f).2, (frameHom_regular_meets f).1⟩, And.left⟩

/-- Direct image onto a singleton encodes the nonemptiness test with a two-element target. -/
def testNonempty (s : Set Bool) : Set Unit := (fun _ ↦ ()) '' s

def companion (t : Set Unit) : Set Bool := (fun _ ↦ ()) ⁻¹' t

theorem test_infomorphism : IsInfomorphism (polarity (Set Bool)) (polarity (Set Unit))
    testNonempty companion := by
  intro s t
  rw [incidence, incidence, Set.disjoint_left, Set.disjoint_left]
  exact ⟨fun h _ ⟨_, hx, rfl⟩ ht ↦ h hx ht, fun h x hx ht ↦ h ⟨x, hx, rfl⟩ ht⟩

theorem test_joins : PreservesJoins testNonempty :=
  adjunction_preservesJoins (h := companion) fun _ _ ↦ Set.image_subset_iff

theorem test_values (s : Set Bool) :
    (() ∈ testNonempty s ↔ s.Nonempty) ∧
    companion ∅ = ∅ ∧ companion Set.univ = Set.univ := by
  simp [testNonempty, companion, Set.Nonempty]

theorem boolean_closure {X : Type*} (s : Set X) : (polarity (Set X)).c s = s := by
  rw [closure_eq, compl_compl]

theorem test_regular_action (s : (polarity (Set Bool)).Extent) :
    (conceptLeft (polarity (Set Unit)) testNonempty (polarity (Set Bool)) s).val =
      testNonempty s.val := boolean_closure _

theorem test_fails_meet :
    testNonempty ({true} ∩ {false}) ≠ testNonempty {true} ∩ testNonempty {false} := by
  intro h
  have hm : () ∈ testNonempty ({true} ∩ {false}) :=
    h ▸ ⟨⟨true, rfl, rfl⟩, ⟨false, rfl, rfl⟩⟩
  obtain ⟨_, ⟨rfl, he⟩, _⟩ := hm
  cases he

/-- The induced map on these Boolean frames cannot be a frame homomorphism. -/
theorem test_has_no_frameFactor : ¬ ∃! H, FrameFactor testNonempty H := by
  intro h
  have meets := ((frameFactor_iff testNonempty).mp h).2.2 {true} {false}
  simp only [compl_compl] at meets
  exact test_fails_meet meets

end CharacterizationsChecks.Booleanization
