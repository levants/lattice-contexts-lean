module

public import LimitsChecks.UnrestrictedEqualizers
public import LimitsChecks.MonicInjection

/-! # The existence criterion for unrestricted equalizers (Section 12)

The object map is a bijection onto the agreement set, with an independently chosen
complete lattice order on its domain. On attributes we keep the set coequalizer.
-/

@[expose] public section
noncomputable section
universe u
namespace LimitsChecks.UnrestrictedEqualizers

open CharacterizationsChecks BondChecks BondChecks.Categorical CategoryTheory CategoryTheory.Limits
open Lean.Order Lean.Order.PartialOrder

variable {K L : FunctionalContext.{u}} (f h : K ⟶ L)

/-- The incidence row at an agreement point. -/
def row (a : Objects f h) : Set K.original.attributes :=
  {t | K.original.context.incidence a.val t}

/-- Incidence form of the object join identity, also for the empty predicate. -/
def RowLaw {M : Type u} [Lean.Order.CompleteLattice M] (m : M → K.original.objects) : Prop :=
  ∀ (S : M → Prop) t, K.original.context.incidence (m (Sup S)) t ↔
    ∀ a, S a → K.original.context.incidence (m a) t

/-- Passing through the attribute map reduces the identity to the source column law. -/
theorem arrow_rows {Z : FunctionalContext.{u}} (k : Z ⟶ K) : RowLaw (K := K) k.obj := by
  intro S t
  rw [← k.law]
  exact ⟨fun H a ha ↦ (k.law a t).mp (Z.original.context.lower_left (le_sup S ha) H),
    fun H ↦ Z.original.context.join_left S _ (fun a ha ↦ (k.law a t).mpr (H a ha))⟩

/-- The row law says exactly that the row generator takes object joins to meets. -/
theorem rowLaw_iff {M : Type u} [Lean.Order.CompleteLattice M] (m : M → K.original.objects) :
    RowLaw (K := K) m ↔ ∀ S : M → Prop, K.original.context.F (m (Sup S)) =
      iInf (fun a : {x // S x} ↦ K.original.context.F (m a.val)) := by
  have spec (S : M → Prop) (t : K.original.attributes) :
      t ⊑ iInf (fun a : {x // S x} ↦ K.original.context.F (m a.val)) ↔
        ∀ a, S a → K.original.context.incidence (m a) t :=
    ⟨fun ht a ha ↦ (K.original.context.incidence_iff_le_F _ _).mpr
        (rel_trans ht (iInf_le (fun x : {x // S x} ↦ K.original.context.F (m x.val)) ⟨a, ha⟩)),
      fun H ↦ le_iInf _ (fun a ↦ (K.original.context.incidence_iff_le_F _ _).mp
        (H a.val a.property))⟩
  constructor
  · intro H S
    have e (t) := ((K.original.context.incidence_iff_le_F (m (Sup S)) t).symm.trans
      (H S t)).trans (spec S t).symm
    exact rel_antisymm ((e _).mp rel_refl) ((e _).mpr rel_refl)
  · intro H S t
    rw [K.original.context.incidence_iff_le_F, H S, spec]

/-- A limiting fork hits each agreement point, using the image of its bottom for the probe. -/
theorem object_image {s : Fork f h} (hs : IsLimit s) :
    Function.Injective s.ι.obj ∧ Set.range s.ι.obj = {a | f.obj a = h.obj a} := by
  classical
  let := mono_of_isLimit_fork hs
  refine ⟨MonicInjection.obj_injective s.ι, Set.Subset.antisymm
    (MonicInjection.fork_range_subset s) ?_⟩
  intro a ha
  change f.obj a = h.obj a at ha
  let b := s.ι.obj (Sup (fun _ ↦ False))
  have hb : f.obj b = h.obj b := MonicInjection.fork_range_subset s ⟨_, rfl⟩
  have full (t) : K.original.context.incidence b t :=
    (s.ι.law _ t).mp (s.pt.original.context.join_left _ _ (fun _ hf ↦ hf.elim))
  let k : MonicInjection.probe ⟶ K := {
    obj := fun z ↦ if z PUnit.unit then a else b
    attr := fun t _ ↦ ¬ K.original.context.incidence a t
    law := by
      intro z t
      change (∀ i, z i → ∀ _ : PUnit, ¬ K.original.context.incidence a t → False) ↔
        K.original.context.incidence (if z PUnit.unit then a else b) t
      by_cases hz : z PUnit.unit
      · simp [hz]
      · simp [hz, full] }
  have eq : k ≫ f = k ≫ h := by
    apply Info.ext
    · funext z
      change f.obj (if z PUnit.unit then a else b) = h.obj (if z PUnit.unit then a else b)
      split <;> assumption
    · funext v i
      change (¬ K.original.context.incidence a (f.attr v)) =
        (¬ K.original.context.incidence a (h.attr v))
      rw [f.law, h.law, ha]
  obtain ⟨l, hl⟩ := Fork.IsLimit.lift' hs k eq
  refine ⟨l.obj (fun _ ↦ True), ?_⟩
  have val := congrArg (fun j : MonicInjection.probe ⟶ K ↦ j.obj (fun _ ↦ True)) hl
  exact val.trans (by simp [k])

/-- Meet closure of the row generators, indexed by arbitrary families of agreement points. -/
def MeetClosed : Prop :=
  ∀ (T : Type u) (a : T → Objects f h), ∃ b : Objects f h,
    K.original.context.F b.val = iInf (fun i ↦ K.original.context.F (a i).val)

/-- The join in the closed-extent lattice closes the join of the closed values. -/
def ExtentJoinClosed : Prop :=
  ∀ (T : Type u) (a : T → Objects f h), ∃ b : Objects f h,
    K.original.context.c b.val =
      K.original.context.c (iSup (fun i ↦ K.original.context.c (a i).val))

/-- Equality of row generators is equivalent to equality of their principal rows. -/
theorem meet_iff_intersections : MeetClosed f h ↔ QuotientColumns.Intersections (row f h) := by
  constructor
  · intro H S
    obtain ⟨b, hb⟩ := H {x // S x} Subtype.val
    rw [← F_iSup K.original.context (fun i : {x // S x} ↦ i.val.val)] at hb
    refine ⟨b, Set.ext fun t ↦ ?_⟩
    change K.original.context.incidence b.val t ↔ ∀ x, S x → t ∈ row f h x
    rw [K.original.context.incidence_iff_le_F, hb, ← K.original.context.incidence_iff_le_F,
      incidence_iSup_left]
    exact ⟨fun k x hx ↦ k ⟨x, hx⟩, fun k i ↦ k i.val i.property⟩
  · intro H T a
    obtain ⟨b, hb⟩ := H (fun x ↦ ∃ i, a i = x)
    refine ⟨b, ?_⟩
    rw [← F_iSup K.original.context (fun i ↦ (a i).val)]
    apply sup_congr
    intro t
    rw [incidence_iSup_left]
    change t ∈ row f h b ↔ _
    rw [hb]
    exact ⟨fun k i ↦ k (a i) ⟨i, rfl⟩, fun k _ ⟨i, hi⟩ ↦ hi ▸ k i⟩

/-- The restricted Galois anti-isomorphism exchanges the two closure conditions. -/
theorem meet_iff_extents : MeetClosed f h ↔ ExtentJoinClosed f h := by
  have e (T : Type u) (a : T → Objects f h) :
      K.original.context.F (iSup (fun i ↦ K.original.context.c (a i).val)) =
        iInf (fun i ↦ K.original.context.F (a i).val) :=
    (F_iSup _ _).trans (iInf_congr (fun i ↦ K.original.context.FGF (a i).val))
  constructor
  · intro H T a
    obtain ⟨b, hb⟩ := H T a
    exact ⟨b, congrArg K.original.context.G (hb.trans (e T a).symm)⟩
  · intro H T a
    obtain ⟨b, hb⟩ := H T a
    have eq := congrArg K.original.context.F hb
    exact ⟨b, (K.original.context.FGF b.val).symm.trans
      (eq.trans ((K.original.context.FGF _).trans (e T a)))⟩

variable {M : Type u} [Lean.Order.CompleteLattice M] (e : M ≃ Objects f h)

/-- The pulled-back column at a quotient class is its inverse image under the bijection. -/
def pulled (a : M) (x : Attributes f h) := e a ∈ column f h x

/-- A compatible injection onto the agreement set supplies the complete object columns. -/
def realizedContext (law : RowLaw (K := K) (fun a ↦ (e a).val)) :
    Context M (Attributes f h) where
  incidence := pulled f h e
  lower_left := by
    intro a b x hab hb
    obtain ⟨t, rfl⟩ := Function.Coequalizer.mk_surjective _ _ x
    let S := fun z ↦ z = a ∨ z = b
    have eq : Sup S = b := by
      refine rel_antisymm (sup_le S ?_) (le_sup S (Or.inr rfl))
      rintro _ (rfl | rfl)
      · exact hab
      · exact rel_refl
    exact (law S t).mp (by rw [eq]; exact hb) a (Or.inl rfl)
  lower_right := fun hxy hy ↦ hxy.1 hy
  join_left := by
    intro S x all
    obtain ⟨t, rfl⟩ := Function.Coequalizer.mk_surjective _ _ x
    exact (law S t).mpr all
  join_right := by
    intro a S all
    unfold pulled
    rw [QuotientColumns.sup_column (column f h) (intersections f h) S]
    exact all

/-- The given order supports the prescribed incidence exactly when it satisfies the row law. -/
theorem galois_iff :
    (∃ E : Context M (Attributes f h), E.incidence = pulled f h e) ↔
      RowLaw (K := K) (fun a ↦ (e a).val) := by
  constructor
  · rintro ⟨E, he⟩ S t
    have ht (a : M) : K.original.context.incidence (e a).val t ↔ E.incidence a (q f h t) := by
      rw [he]
      exact Iff.rfl
    exact (ht _).trans ⟨fun H a ha ↦ (ht _).mpr (E.lower_left (le_sup S ha) H),
      fun H ↦ E.join_left _ _ (fun a ha ↦ (ht a).mp (H a ha))⟩
  · exact fun law ↦ ⟨realizedContext f h e law, rfl⟩

variable (law : RowLaw (K := K) (fun a ↦ (e a).val))

/-- The chosen domain with the quotient attributes. -/
def realizedObject : FunctionalContext.{u} := ⟨ofContext (realizedContext f h e law)⟩

/-- Its object function is the supplied injection and its attribute function is the quotient. -/
def realizedArrow : realizedObject f h e law ⟶ K where
  obj a := (e a).val
  attr := q f h
  law a := quotient_incidence f h (e a)

/-- Both component equations in the unrestricted category. -/
def realizedFork : Fork f h :=
  Fork.ofι (f := f) (g := h) (realizedArrow f h e law)
    (Info.ext (funext fun a ↦ (e a).property) (funext (Function.Coequalizer.condition _ _)))

/-- The set-theoretic factorizations together satisfy the infomorphism law. -/
def realizedLift (s : Fork f h) : s.pt ⟶ realizedObject f h e law where
  obj z := e.symm ⟨s.ι.obj z, congrArg (fun k : s.pt ⟶ L ↦ k.obj z) s.condition⟩
  attr := Function.Coequalizer.desc _ _ s.ι.attr
    (funext (fun v ↦ congrArg (fun k : s.pt ⟶ L ↦ k.attr v) s.condition))
  law := by
    intro z x
    obtain ⟨t, rfl⟩ := Function.Coequalizer.mk_surjective _ _ x
    let a : Objects f h :=
      ⟨s.ι.obj z, congrArg (fun k : s.pt ⟶ L ↦ k.obj z) s.condition⟩
    change s.pt.original.context.incidence z (s.ι.attr t) ↔
      e (e.symm a) ∈ column f h (q f h t)
    rw [Equiv.apply_symm_apply]
    exact s.ι.law z t

/-- Universal property for every compatible order and every bijection onto the agreement set. -/
def realizedIsLimit : IsLimit (realizedFork f h e law) := by
  refine Fork.IsLimit.mk _ (realizedLift f h e law) ?_ ?_
  · intro s
    apply Info.ext
    · funext z
      exact congrArg Subtype.val (e.apply_symm_apply
        ⟨s.ι.obj z, congrArg (fun k : s.pt ⟶ L ↦ k.obj z) s.condition⟩)
    · rfl
  · intro s n hn
    apply Info.ext
    · funext z
      apply e.injective
      simp only [realizedLift, Equiv.apply_symm_apply]
      exact Subtype.ext (congrArg (fun k : s.pt ⟶ K ↦ k.obj z) hn)
    · funext x
      obtain ⟨t, rfl⟩ := Function.Coequalizer.mk_surjective _ _ x
      exact congrArg (fun k : s.pt ⟶ K ↦ k.attr t) hn

/-- Condition (iv), with the injection and its exact image bundled as an equivalence. -/
def Realizable : Prop :=
  ∃ (M : Type u) (_ : Lean.Order.CompleteLattice M) (e : M ≃ Objects f h),
    RowLaw (K := K) (fun a ↦ (e a).val)

/-- Ordering the fibers of equal rows realizes the agreement set itself. -/
theorem realizable_of_rows (closed : QuotientColumns.Intersections (row f h)) :
    Realizable f h := by
  let ord := QuotientColumns.completeLattice _ closed
  refine ⟨Objects f h, ord, Equiv.refl _, ?_⟩
  intro S t
  change t ∈ row f h (@Sup _ ord S) ↔ ∀ a, S a → t ∈ row f h a
  rw [QuotientColumns.sup_column _ closed]
  exact Iff.rfl

/-- Every admissible realization yields all intersections, even the empty one. -/
theorem rows_of_realizable (hr : Realizable f h) : QuotientColumns.Intersections (row f h) := by
  obtain ⟨M, ord, e, law⟩ := hr
  intro S
  refine ⟨e (Sup (fun a ↦ S (e a))), Set.ext fun t ↦ ?_⟩
  refine (law _ t).trans ⟨?_, fun H a ha ↦ H (e a) ha⟩
  intro H x hx
  obtain ⟨a, rfl⟩ := e.surjective x
  exact H a hx

/-- A limiting fork gives a realization, and any realization constructs a limiting fork. -/
theorem hasEqualizer_iff_realizable : HasEqualizer f h ↔ Realizable f h := by
  constructor
  · intro he
    let s := Fork.ofι (equalizer.ι f h) (equalizer.condition f h)
    obtain ⟨inj, im⟩ := object_image f h (s := s) (equalizerIsEqualizer f h)
    let m : s.pt.original.objects → Objects f h := fun x ↦
      ⟨s.ι.obj x, congrArg (fun k : s.pt ⟶ L ↦ k.obj x) s.condition⟩
    have surj : Function.Surjective m := by
      intro a
      have mem : a.val ∈ Set.range s.ι.obj := by rw [im]; exact a.property
      obtain ⟨x, hx⟩ := mem
      exact ⟨x, Subtype.ext hx⟩
    exact ⟨_, s.pt.original.objectLattice,
      Equiv.ofBijective m ⟨fun _ _ hx ↦ inj (congrArg Subtype.val hx), surj⟩, arrow_rows s.ι⟩
  · rintro ⟨M, ord, e, law⟩
    exact ⟨⟨realizedFork f h e law, realizedIsLimit f h e law⟩⟩

/-- The unrestricted equalizer criterion in row generators. -/
theorem hasEqualizer_iff_meets : HasEqualizer f h ↔ MeetClosed f h :=
  (hasEqualizer_iff_realizable f h).trans
    ((Iff.intro (rows_of_realizable f h) (realizable_of_rows f h)).trans
      (meet_iff_intersections f h).symm)

/-- Equivalent criterion in the closed-extent lattice. -/
theorem hasEqualizer_iff_extents : HasEqualizer f h ↔ ExtentJoinClosed f h :=
  (hasEqualizer_iff_meets f h).trans (meet_iff_extents f h)

open scoped Std.Internal.Order

/-- Interchanging the two extrema of the Boolean square fixes the two atoms. -/
def swapExtrema : MonicInjection.square ⟶ MonicInjection.square where
  obj x := (¬x.2, ¬x.1)
  attr := id
  law _ _ := Iff.rfl

/-- Parametrize all agreement points by the two truth values. -/
def atomEquiv : Prop ≃ Objects (𝟙 MonicInjection.square) swapExtrema where
  toFun p := ⟨(¬p, p), by
    change (¬p, p) = (¬p, ¬¬p)
    simp⟩
  invFun a := a.val.2
  left_inv _ := rfl
  right_inv a := by
    apply Subtype.ext
    exact Prod.ext (congrArg Prod.fst a.property).symm rfl

/-- Each parametrization, in particular either chain order, gives the limiting fork. -/
def atomIsLimit (e : Prop ≃ Objects (𝟙 MonicInjection.square) swapExtrema) :
    IsLimit (realizedFork _ _ e (by
      intro S t
      exact ⟨fun _ _ _ ↦ trivial, fun _ ↦ trivial⟩)) :=
  realizedIsLimit _ _ e _

end LimitsChecks.UnrestrictedEqualizers
end
