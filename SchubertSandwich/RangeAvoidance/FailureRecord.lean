import SchubertSandwich.RangeAvoidance.TreeEvaluation

/-! # The linear-size first-failure record

The wire-level mathematical record contains the failed address, its two child
roots, and the completed left root at each right turn, in root-to-failure
order. Parsing this data recovers the unique failure spine when its shape is
correct; no complete subtree is stored.
-/

namespace RangeAvoidance

/-- The exact first-failure data, before fixed-width encoding and zero padding. -/
structure FailureRecord (α : Type*) where
  /-- The root-to-failure address; false denotes left and true denotes right. -/
  address : List Bool
  /-- The completed left-child root at the failed vertex. -/
  leftRoot : α
  /-- The completed right-child root at the failed vertex. -/
  rightRoot : α
  /-- One completed left-sibling root for each right turn, in path order. -/
  leftSiblings : List α
  deriving DecidableEq

/-- Flatten a postorder failure spine into its address and stored roots. -/
def TreeFailure.toRecord {α : Type*} : TreeFailure α → FailureRecord α
  | .here a b => ⟨[], a, b, []⟩
  | .left f => ⟨false :: f.toRecord.address, f.toRecord.leftRoot,
      f.toRecord.rightRoot, f.toRecord.leftSiblings⟩
  | .right a f => ⟨true :: f.toRecord.address, f.toRecord.leftRoot,
      f.toRecord.rightRoot, a :: f.toRecord.leftSiblings⟩

private def parseFailure {α : Type*} : List Bool → α → α → List α → Option (TreeFailure α)
  | [], a, b, [] => some (.here a b)
  | [], _, _, _ :: _ => none
  | false :: p, a, b, roots => (parseFailure p a b roots).map TreeFailure.left
  | true :: _, _, _, [] => none
  | true :: p, a, b, root :: roots =>
    (parseFailure p a b roots).map (TreeFailure.right root)

/-- Parse the exact address-dependent record shape; surplus or missing siblings are rejected. -/
def FailureRecord.parse {α : Type*} (r : FailureRecord α) : Option (TreeFailure α) :=
  parseFailure r.address r.leftRoot r.rightRoot r.leftSiblings

/-- Every failure spine has exactly its prescribed parse. -/
@[simp] theorem TreeFailure.parse_toRecord {α : Type*} (f : TreeFailure α) :
    f.toRecord.parse = some f := by
  induction f with
  | here a b => rfl
  | left f ih => simpa only [TreeFailure.toRecord, FailureRecord.parse, parseFailure,
      Option.map_some] using congrArg (Option.map TreeFailure.left) ih
  | right a f ih => simpa only [TreeFailure.toRecord, FailureRecord.parse, parseFailure,
      Option.map_some] using congrArg (Option.map (TreeFailure.right a)) ih

/-- Distinct first-failure spines have distinct address-and-root records. -/
theorem TreeFailure.toRecord_injective {α : Type*} :
    Function.Injective (TreeFailure.toRecord (α := α)) := by
  intro f g h
  have hp := congrArg FailureRecord.parse h
  simpa only [TreeFailure.parse_toRecord, Option.some.injEq] using hp

private theorem parseFailure_fields {α : Type*} (p : List Bool) (a b : α)
    (roots : List α) (f : TreeFailure α) (hf : parseFailure p a b roots = some f) :
    f.toRecord = ⟨p, a, b, roots⟩ := by
  induction p generalizing roots f with
  | nil =>
    cases roots with
    | nil => cases hf; rfl
    | cons r roots => cases hf
  | cons turn p ih =>
    cases turn with
    | false =>
      cases hp : parseFailure p a b roots with
      | none => simp only [parseFailure, hp, Option.map_none] at hf; cases hf
      | some g =>
        simp only [parseFailure, hp, Option.map_some, Option.some.injEq] at hf
        subst f
        have hg := ih roots g hp
        simp only [TreeFailure.toRecord, hg]
    | true =>
      cases roots with
      | nil => cases hf
      | cons r roots =>
        cases hp : parseFailure p a b roots with
        | none => simp only [parseFailure, hp, Option.map_none] at hf; cases hf
        | some g =>
          simp only [parseFailure, hp, Option.map_some, Option.some.injEq] at hf
          subst f
          have hg := ih roots g hp
          simp only [TreeFailure.toRecord, hg]

/-- Successful parsing recovers exactly the proposed address and every stored root. -/
theorem FailureRecord.parse_eq_some_iff {α : Type*} (r : FailureRecord α) (f : TreeFailure α) :
    r.parse = some f ↔ f.toRecord = r := by
  constructor
  · intro hf
    exact parseFailure_fields r.address r.leftRoot r.rightRoot r.leftSiblings f hf
  · intro hf
    rw [← hf, TreeFailure.parse_toRecord]

/-- The sibling-list length is exactly the number of right turns in a parsed record. -/
theorem TreeFailure.leftSiblings_length {α : Type*} (f : TreeFailure α) :
    f.toRecord.leftSiblings.length = f.toRecord.address.count true := by
  induction f with
  | here a b => rfl
  | left f ih => simpa [TreeFailure.toRecord] using ih
  | right a f ih => simpa [TreeFailure.toRecord] using congrArg Nat.succ ih

/-- The parser accepts precisely one sibling root for each right turn and no surplus roots. -/
theorem FailureRecord.parse_exists_iff {α : Type*} (r : FailureRecord α) :
    (∃ f, r.parse = some f) ↔ r.leftSiblings.length = r.address.count true := by
  constructor
  · rintro ⟨f, hf⟩
    rw [← (FailureRecord.parse_eq_some_iff r f).mp hf]
    exact TreeFailure.leftSiblings_length f
  · cases r with
    | mk address a b roots =>
      change roots.length = address.count true →
        ∃ f, parseFailure address a b roots = some f
      induction address generalizing roots with
      | nil =>
        intro h
        have hr : roots = [] := List.eq_nil_of_length_eq_zero h
        subst roots
        exact ⟨.here a b, rfl⟩
      | cons turn address ih =>
        cases turn with
        | false =>
          intro h
          obtain ⟨f, hf⟩ := ih roots (by simpa using h)
          exact ⟨.left f, by simp only [parseFailure, hf, Option.map_some]⟩
        | true =>
          intro h
          cases roots with
          | nil => simp at h
          | cons root roots =>
            obtain ⟨f, hf⟩ := ih roots (by simpa using h)
            exact ⟨.right root f, by simp only [parseFailure, hf, Option.map_some]⟩

variable {α : Type*} [Fintype α] [LinearOrder α]

/-- Validity asserts the exact postorder first failure represented by the stored data. -/
def FailureRecord.Valid (D : α → α × α) (leaf : List Bool → α) (h : ℕ)
    (r : FailureRecord α) : Prop :=
  ∃ f, r.parse = some f ∧ treeValid D leaf h (.failure f)

/-- Every valid failure occurs at an internal address of the prescribed tree. -/
theorem TreeFailure.valid_address_lt (D : α → α × α) (leaf : List Bool → α) (h : ℕ)
    (f : TreeFailure α) (hf : treeValid D leaf h (.failure f)) :
    f.toRecord.address.length < h := by
  induction h generalizing leaf f with
  | zero => exact False.elim hf
  | succ h ih =>
    cases f with
    | here a b => exact Nat.zero_lt_succ h
    | left f =>
      exact Nat.succ_lt_succ (ih _ _ hf)
    | right a f =>
      exact Nat.succ_lt_succ (ih _ _ hf.2)

/-- The failed ordered pair of any valid postorder spine is outside the map's range. -/
theorem TreeFailure.valid_excludes (D : α → α × α) (leaf : List Bool → α) (h : ℕ)
    (f : TreeFailure α) (hf : treeValid D leaf h (.failure f)) :
    ∀ a, D a ≠ (f.toRecord.leftRoot, f.toRecord.rightRoot) := by
  induction h generalizing leaf f with
  | zero => exact False.elim hf
  | succ h ih =>
    cases f with
    | here a b => exact (leastPreimage_eq_none_iff D (a, b)).mp hf.2.2
    | left f => exact ih (fun p => leaf (false :: p)) f hf
    | right a f => exact ih (fun p => leaf (true :: p)) f hf.2

/-- The record's decoded failed pair is genuinely omitted by the two-output map. -/
theorem FailureRecord.Valid.excludes (D : α → α × α) (leaf : List Bool → α) (h : ℕ)
    {r : FailureRecord α} (hr : r.Valid D leaf h) :
    ∀ a, D a ≠ (r.leftRoot, r.rightRoot) := by
  obtain ⟨f, hparse, hf⟩ := hr
  rw [← (FailureRecord.parse_eq_some_iff r f).mp hparse]
  exact TreeFailure.valid_excludes D leaf h f hf

/-- Valid records have an internal address and exactly the required sibling-list length. -/
theorem FailureRecord.Valid.shape (D : α → α × α) (leaf : List Bool → α) (h : ℕ)
    {r : FailureRecord α} (hr : r.Valid D leaf h) :
    r.address.length < h ∧ r.leftSiblings.length = r.address.count true := by
  obtain ⟨f, hparse, hf⟩ := hr
  rw [← (FailureRecord.parse_eq_some_iff r f).mp hparse]
  exact ⟨TreeFailure.valid_address_lt D leaf h f hf, TreeFailure.leftSiblings_length f⟩

/-- At most one failure record is valid for a fixed complete-tree leaf prescription. -/
theorem FailureRecord.valid_unique (D : α → α × α) (leaf : List Bool → α) (h : ℕ)
    {r s : FailureRecord α} (hr : r.Valid D leaf h) (hs : s.Valid D leaf h) : r = s := by
  obtain ⟨f, hrf, hf⟩ := hr
  obtain ⟨g, hsg, hg⟩ := hs
  have heq : f = g := TreeOutcome.failure.inj
    ((treeRun_eq_of_valid D leaf h _ hf).symm.trans (treeRun_eq_of_valid D leaf h _ hg))
  exact ((FailureRecord.parse_eq_some_iff r f).mp hrf).symm.trans
    (heq ▸ (FailureRecord.parse_eq_some_iff s g).mp hsg)

end RangeAvoidance
