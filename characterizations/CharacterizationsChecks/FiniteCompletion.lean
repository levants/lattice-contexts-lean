module

public import CharacterizationsChecks.Completion
public import Mathlib.Data.List.Basic

/-! # Finite completion from the source lattice and the distinct target columns (Section 6) -/

@[expose] public section

namespace CharacterizationsChecks.FiniteCompletion

open Lean.Order Lean.Order.PartialOrder

variable {X U Y V : Type*}
variable [CompleteLattice X] [CompleteLattice U] [CompleteLattice Y] [CompleteLattice V]

/-- The enumerated source and supplied bottom and binary-join operations. -/
structure SourceTable (X : Type*) [CompleteLattice X] where
  rows : List X
  covers : ∀ a, a ∈ rows
  bottom : X
  bottom_le : ∀ b, bottom ⊑ b
  join : X → X → X
  join_le : ∀ a b c, join a b ⊑ c ↔ a ⊑ c ∧ b ⊑ c

variable [DecidableRel (fun a b : Y ↦ a ⊑ b)]

/-- The first pass accumulates the join of all rows passing the target comparison. -/
def scan (T : SourceTable X) (f : X → Y) (C : Y) (rows : List X) (start : X) : X :=
  rows.foldl (fun d a ↦ if f a ⊑ C then T.join d a else d) start

theorem scan_le_iff (T : SourceTable X) (f : X → Y) (C : Y)
    (rows : List X) (start b : X) :
    scan T f C rows start ⊑ b ↔ start ⊑ b ∧ ∀ a ∈ rows, f a ⊑ C → a ⊑ b := by
  induction rows generalizing start with
  | nil => simp [scan]
  | cons a rows ih =>
    change scan T f C rows (if f a ⊑ C then T.join start a else start) ⊑ b ↔ _
    by_cases ha : f a ⊑ C
    · simp only [ite_eq_left ha, ih, T.join_le, List.forall_mem_cons]
      simp [ha, and_assoc]
    · simp [ha, ih]

theorem scan_eq_residual (T : SourceTable X) (f : X → Y) (C : Y) :
    scan T f C T.rows T.bottom = residual f C := by
  apply rel_antisymm
  · exact (scan_le_iff ..).mpr ⟨T.bottom_le _, fun _ _ ha ↦ le_residual ha⟩
  · apply sup_le
    exact fun a ha ↦ ((scan_le_iff ..).mp rel_refl).2 a (T.covers a) ha

/-- Failure either identifies a mismatching row or returns a nonclosed generator. -/
inductive ColumnResult (X U : Type*) where
  | mismatch (row : X)
  | nonclosed (generator : X)
  | success (value : U)

variable [DecidableRel (fun a b : X ↦ a ⊑ b)] [DecidableEq X]

/-- The second pass stops at its first incidence mismatch, then tests closedness. -/
def checkColumn (T : SourceTable X) (f : X → Y) (close : X → X) (attr : X → U)
    (C : Y) : ColumnResult X U :=
  let d := scan T f C T.rows T.bottom
  match T.rows.find? (fun a ↦ decide (¬ (a ⊑ d ↔ f a ⊑ C))) with
  | some a => .mismatch a
  | none => if close d = d then .success (attr d) else .nonclosed d

theorem checkColumn_success_iff (T : SourceTable X) (f : X → Y) (I : Context X U)
    (C : Y) (u : U) :
    checkColumn T f I.c I.F C = .success u ↔
      (∀ a, f a ⊑ C ↔ a ⊑ residual f C) ∧
        I.c (residual f C) = residual f C ∧ I.F (residual f C) = u := by
  unfold checkColumn
  simp only [scan_eq_residual]
  cases h : T.rows.find? _ with
  | some a =>
    have bad := List.find?_some h
    simp only [decide_eq_true_eq] at bad
    constructor
    · intro he; cases he
    · rintro ⟨hall, -⟩; exact (bad (hall a).symm).elim
  | none =>
    have good (a : X) : f a ⊑ C ↔ a ⊑ residual f C := by
      have hrow := (List.find?_eq_none.mp h) a (T.covers a)
      exact Iff.symm (by simpa using hrow)
    by_cases hc : I.c (residual f C) = residual f C <;> simp [hc, good]

theorem mismatch_certifies (T : SourceTable X) (f : X → Y) (I : Context X U)
    (C : Y) (a : X) (h : checkColumn T f I.c I.F C = .mismatch a) :
    ¬ (a ⊑ residual f C ↔ f a ⊑ C) := by
  unfold checkColumn at h
  simp only [scan_eq_residual] at h
  cases he : T.rows.find? _ with
  | some z =>
    rw [he] at h
    cases h
    simpa using List.find?_some he
  | none =>
    rw [he] at h
    by_cases hc : I.c (residual f C) = residual f C <;> simp [hc] at h

theorem nonclosed_certifies (T : SourceTable X) (f : X → Y) (I : Context X U)
    (C : Y) (d : X) (h : checkColumn T f I.c I.F C = .nonclosed d) :
    d = residual f C ∧ I.c d ≠ d ∧ ∀ a, f a ⊑ C ↔ a ⊑ d := by
  unfold checkColumn at h
  simp only [scan_eq_residual] at h
  cases he : T.rows.find? _ with
  | some z => rw [he] at h; cases h
  | none =>
    rw [he] at h
    by_cases hc : I.c (residual f C) = residual f C
    · simp [hc] at h
    · simp only [hc, ↓reduceIte, ColumnResult.nonclosed.injEq] at h
      subst d
      refine ⟨rfl, hc, fun a ↦ Iff.symm ?_⟩
      have hrow := (List.find?_eq_none.mp he) a (T.covers a)
      simpa using hrow

def ColumnResult.passed (r : ColumnResult X U) : Bool :=
  match r with
  | .success _ => true
  | _ => false

theorem passed_iff {A B : Type*} (r : ColumnResult A B) : r.passed ↔ ∃ u, r = .success u := by
  cases r <;> simp [ColumnResult.passed]

/-- An empty inverse image necessarily disagrees with its principal ideal at bottom. -/
theorem empty_column_rejected (T : SourceTable X) (f : X → Y) (I : Context X U)
    (C : Y) (hempty : ∀ a, ¬ f a ⊑ C) :
    scan T f C T.rows T.bottom = T.bottom ∧
      ¬ (T.bottom ⊑ T.bottom ↔ f T.bottom ⊑ C) ∧
      (checkColumn T f I.c I.F C).passed = false := by
  have hscan : scan T f C T.rows T.bottom = T.bottom := rel_antisymm
    ((scan_le_iff ..).mpr ⟨rel_refl, fun a _ h ↦ (hempty a h).elim⟩) (T.bottom_le _)
  refine ⟨hscan, fun he ↦ hempty _ (he.mp rel_refl), ?_⟩
  cases h : checkColumn T f I.c I.F C with
  | mismatch | nonclosed => rfl
  | success u =>
    have hp := ((checkColumn_success_iff ..).mp h).1 T.bottom
    exact (hempty _ (hp.mpr (T.bottom_le _))).elim

/-- The given column generators are distinct and indexed once for each target attribute. -/
structure ColumnIndex (J : Context Y V) where
  generators : Array Y
  distinct : generators.toList.Nodup
  index : V → Fin generators.size
  value : ∀ v, generators[index v] = J.G v
  used : ∀ k, ∃ v, index v = k

/-- Compute and store one result for each distinct generator. -/
def buildTable (T : SourceTable X) (f : X → Y) (close : X → X) (attr : X → U)
    (generators : Array Y) : Array (ColumnResult X U) :=
  generators.map (checkColumn T f close attr)

/-- All columns pass exactly when a companion exists; repeated attributes share an entry. -/
theorem table_passes_iff (T : SourceTable X) (f : X → Y) (I : Context X U)
    (J : Context Y V) (cols : ColumnIndex J) :
    (buildTable T f I.c I.F cols.generators).all ColumnResult.passed ↔
      ∃ g, IsInfomorphism I J f g := by
  rw [principal_completion_iff]
  rw [Array.all_eq_true]
  simp only [buildTable, Array.size_map, Array.getElem_map]
  constructor
  · intro h v
    have hs := (passed_iff _).mp (h _ (cols.index v).isLt)
    obtain ⟨u, hu⟩ := hs
    change checkColumn T f I.c I.F (cols.generators[cols.index v]) = .success u at hu
    rw [cols.value v] at hu
    obtain ⟨hp, hc, -⟩ := (checkColumn_success_iff ..).mp hu
    exact ⟨_, hc, hp⟩
  · intro h k hk
    obtain ⟨v, hv⟩ := cols.used ⟨k, hk⟩
    have get := congrArg (fun i : Fin cols.generators.size ↦ cols.generators[i.val]) hv
    have heq : cols.generators[k] = J.G v := get.symm.trans (cols.value v)
    rw [heq, passed_iff]
    obtain ⟨b, hb, hp⟩ := h v
    refine ⟨I.F b, (checkColumn_success_iff ..).mpr ?_⟩
    rw [residual_principal hp]
    exact ⟨hp, hb, rfl⟩

theorem stored_companion (T : SourceTable X) (f : X → Y) (I : Context X U)
    (J : Context Y V) (cols : ColumnIndex J) (v : V)
    (h : ∃ g, IsInfomorphism I J f g) :
    (buildTable T f I.c I.F cols.generators)[(cols.index v).val]'(by
      simp [buildTable]) = .success (companion I J f v) := by
  simp only [buildTable, Array.getElem_map]
  change checkColumn T f I.c I.F (cols.generators[cols.index v]) = _
  rw [cols.value]
  apply (checkColumn_success_iff ..).mpr
  obtain ⟨b, hb, he⟩ := (principal_completion_iff I J f).mp h v
  unfold companion
  rw [residual_principal he]
  exact ⟨he, hb, rfl⟩

/-- The rows examined by the mismatch search, including the row that stops it. -/
def inspected {A : Type*} (fails : A → Bool) : List A → Nat
  | [] => 0
  | a :: rows => if fails a then 1 else inspected fails rows + 1

theorem inspected_le {A : Type*} (fails : A → Bool) (rows : List A) :
    inspected fails rows ≤ rows.length := by
  induction rows with
  | nil => exact Nat.le_refl 0
  | cons a rows ih =>
    cases h : fails a <;> simp [inspected, h, ih]

theorem inspected_when_passes {A : Type*} (fails : A → Bool) (rows : List A)
    (h : rows.find? fails = none) : inspected fails rows = rows.length := by
  have hall := List.find?_eq_none.mp h
  clear h
  induction rows with
  | nil => rfl
  | cons a rows ih =>
    have ha : fails a = false := by simpa using hall a (by simp)
    simp [inspected, ha, ih (fun x hx ↦ hall x (by simp [hx]))]

/-- Row visits by the unconditional first pass and short-circuiting second pass. -/
def rowVisits (T : SourceTable X) (f : X → Y) (C : Y) : Nat :=
  let d := scan T f C T.rows T.bottom
  T.rows.length + inspected (fun a ↦ decide (¬ (a ⊑ d ↔ f a ⊑ C))) T.rows

omit [DecidableEq X] in
theorem rowVisits_bound (T : SourceTable X) (f : X → Y) (generators : List Y) :
    (generators.map (rowVisits T f)).sum ≤ 2 * T.rows.length * generators.length := by
  induction generators with
  | nil => simp
  | cons C cs ih =>
    have h := inspected_le
      (fun a ↦ decide (¬ (a ⊑ scan T f C T.rows T.bottom ↔ f a ⊑ C))) T.rows
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    have one : rowVisits T f C ≤ 2 * T.rows.length := by
      change T.rows.length + inspected _ T.rows ≤ _
      omega
    omega

omit [CompleteLattice U] in
/-- The table stores exactly one outcome per supplied generator. -/
theorem table_size (T : SourceTable X) (f : X → Y) (close : X → X) (attr : X → U)
    (generators : Array Y) :
    (buildTable T f close attr generators).size = generators.size :=
  Array.size_map

end CharacterizationsChecks.FiniteCompletion
