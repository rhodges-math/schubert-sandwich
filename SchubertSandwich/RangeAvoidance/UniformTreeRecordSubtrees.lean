import SchubertSandwich.RangeAvoidance.UniformTreeCodec
import SchubertSandwich.RangeAvoidance.FailureRecordLocal

/-! # Completed subtrees indexed by address level

A right turn stores the completed left sibling at that level. The terminal level
stores the two children of the failed vertex. These positions enumerate exactly the
existing completedSubtrees list without searching for an inverse right-turn rank.
-/

namespace RangeAvoidance

/-- A right turn exposes its left sibling; the terminal level exposes both failed children. -/
def failureSubtreePosition {α : Type*} (r : FailureRecord α) (level : ℕ) (side : Bool) : Prop :=
  level = r.address.length ∨
    level < r.address.length ∧ r.address.getD level false = true ∧ side = false

/-- The stored subtree lies one step after the specified prefix of the failure address. -/
def failureSubtreePath {α : Type*} (r : FailureRecord α) (level : ℕ) (side : Bool) : List Bool :=
  r.address.take level ++ [side]

/-- The remaining height below a vertex at the specified address level. -/
def failureSubtreeHeight (height level : ℕ) : ℕ := height - level - 1

/-- Read a sibling by its preceding-right-turn count, or a failed child at the terminal level. -/
def failureSubtreeRoot {α : Type*} (padding : α) (r : FailureRecord α)
    (level : ℕ) (side : Bool) : α :=
  if level < r.address.length then r.leftSiblings.getD ((r.address.take level).count true) padding
  else if side then r.rightRoot else r.leftRoot

/-- The stored-subtree object associated to a level and side of the failure record. -/
def failureStoredSubtree {α : Type*} (padding : α) (r : FailureRecord α)
    (height level : ℕ) (side : Bool) : StoredSubtree α :=
  ⟨failureSubtreePath r level side, failureSubtreeHeight height level,
    failureSubtreeRoot padding r level side⟩

private theorem position_here {α : Type*} (a b : α) (j : ℕ) (side : Bool) :
    failureSubtreePosition (TreeFailure.here a b).toRecord j side ↔ j = 0 := by
  simp [failureSubtreePosition, TreeFailure.toRecord]

private theorem position_left_zero {α : Type*} (f : TreeFailure α) (side : Bool) :
    ¬failureSubtreePosition (TreeFailure.left f).toRecord 0 side := by
  simp [failureSubtreePosition, TreeFailure.toRecord]

private theorem position_right_zero {α : Type*} (a : α) (f : TreeFailure α) (side : Bool) :
    failureSubtreePosition (TreeFailure.right a f).toRecord 0 side ↔ side = false := by
  simp [failureSubtreePosition, TreeFailure.toRecord]

private theorem position_left_succ {α : Type*} (f : TreeFailure α) (j : ℕ) (side : Bool) :
    failureSubtreePosition (TreeFailure.left f).toRecord (j + 1) side ↔
      failureSubtreePosition f.toRecord j side := by
  simp [failureSubtreePosition, TreeFailure.toRecord]

private theorem position_right_succ {α : Type*} (a : α) (f : TreeFailure α)
    (j : ℕ) (side : Bool) :
    failureSubtreePosition (TreeFailure.right a f).toRecord (j + 1) side ↔
      failureSubtreePosition f.toRecord j side := by
  simp [failureSubtreePosition, TreeFailure.toRecord]

private theorem subtree_here {α : Type*} (padding a b : α) (h : ℕ) (side : Bool) :
    failureStoredSubtree padding (TreeFailure.here a b).toRecord (h + 1) 0 side =
      ⟨[side], h, if side then b else a⟩ := by
  simp [failureStoredSubtree, failureSubtreePath, failureSubtreeHeight,
    failureSubtreeRoot, TreeFailure.toRecord]

private theorem subtree_right_zero {α : Type*} (padding a : α) (f : TreeFailure α) (h : ℕ) :
    failureStoredSubtree padding (TreeFailure.right a f).toRecord (h + 1) 0 false =
      ⟨[false], h, a⟩ := by
  simp [failureStoredSubtree, failureSubtreePath, failureSubtreeHeight,
    failureSubtreeRoot, TreeFailure.toRecord]

private theorem subtree_left_succ {α : Type*} (padding : α) (f : TreeFailure α)
    (h j : ℕ) (side : Bool) :
    failureStoredSubtree padding (TreeFailure.left f).toRecord (h + 1) (j + 1) side =
      (failureStoredSubtree padding f.toRecord h j side).prepend false := by
  simp only [failureStoredSubtree, failureSubtreePath, failureSubtreeHeight,
    failureSubtreeRoot, TreeFailure.toRecord, List.take_succ_cons, List.cons_append,
    List.length_cons, Nat.add_lt_add_iff_right, List.count_cons, StoredSubtree.prepend]
  congr 1
  omega

private theorem subtree_right_succ {α : Type*} (padding a : α) (f : TreeFailure α)
    (h j : ℕ) (side : Bool) :
    failureStoredSubtree padding (TreeFailure.right a f).toRecord (h + 1) (j + 1) side =
      (failureStoredSubtree padding f.toRecord h j side).prepend true := by
  simp only [failureStoredSubtree, failureSubtreePath, failureSubtreeHeight,
    failureSubtreeRoot, TreeFailure.toRecord, List.take_succ_cons, List.cons_append,
    List.length_cons, Nat.add_lt_add_iff_right, List.count_cons, StoredSubtree.prepend]
  congr 1
  omega

private theorem completedSubtrees_levels {α : Type*} (padding : α) (f : TreeFailure α)
    (height : ℕ) (haddress : f.toRecord.address.length < height) (s : StoredSubtree α) :
    s ∈ f.completedSubtrees height ↔
      ∃ (level : ℕ) (side : Bool), failureSubtreePosition f.toRecord level side ∧
        s = failureStoredSubtree padding f.toRecord height level side := by
  induction f generalizing height s with
  | here a b =>
    cases height with
    | zero => omega
    | succ h =>
      simp only [TreeFailure.completedSubtrees, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · intro hs
        rcases hs with rfl | rfl
        · exact ⟨0, false, (position_here a b 0 false).mpr rfl,
            (subtree_here padding a b h false).symm⟩
        · exact ⟨0, true, (position_here a b 0 true).mpr rfl,
            (subtree_here padding a b h true).symm⟩
      · rintro ⟨j, side, hj, rfl⟩
        have hj0 := (position_here a b j side).mp hj
        subst j
        cases side <;> simp only [subtree_here, Bool.false_eq_true, ite_false, ite_true,
          or_true, true_or]
  | left f ih =>
    cases height with
    | zero => omega
    | succ h =>
      have hbound : f.toRecord.address.length < h := by
        simpa only [TreeFailure.toRecord, List.length_cons, Nat.add_lt_add_iff_right]
          using haddress
      rw [TreeFailure.completedSubtrees, List.mem_map]
      constructor
      · rintro ⟨s, hs, rfl⟩
        obtain ⟨j, side, hj, rfl⟩ := (ih h hbound s).mp hs
        exact ⟨j + 1, side, (position_left_succ f j side).mpr hj,
          (subtree_left_succ padding f h j side).symm⟩
      · rintro ⟨j, side, hj, rfl⟩
        cases j with
        | zero => exact (position_left_zero f side hj).elim
        | succ j =>
          refine ⟨failureStoredSubtree padding f.toRecord h j side, ?_, ?_⟩
          · exact (ih h hbound _).mpr ⟨j, side, (position_left_succ f j side).mp hj, rfl⟩
          · exact (subtree_left_succ padding f h j side).symm
  | right a f ih =>
    cases height with
    | zero => omega
    | succ h =>
      have hbound : f.toRecord.address.length < h := by
        simpa only [TreeFailure.toRecord, List.length_cons, Nat.add_lt_add_iff_right]
          using haddress
      rw [TreeFailure.completedSubtrees, List.mem_cons, List.mem_map]
      constructor
      · intro hs
        rcases hs with rfl | ⟨s, hs, rfl⟩
        · exact ⟨0, false, (position_right_zero a f false).mpr rfl,
            (subtree_right_zero padding a f h).symm⟩
        · obtain ⟨j, side, hj, rfl⟩ := (ih h hbound s).mp hs
          exact ⟨j + 1, side, (position_right_succ a f j side).mpr hj,
            (subtree_right_succ padding a f h j side).symm⟩
      · rintro ⟨j, side, hj, rfl⟩
        cases j with
        | zero =>
          have hs := (position_right_zero a f side).mp hj
          subst side
          exact Or.inl (subtree_right_zero padding a f h)
        | succ j =>
          exact Or.inr ⟨failureStoredSubtree padding f.toRecord h j side,
            (ih h hbound _).mpr ⟨j, side, (position_right_succ a f j side).mp hj, rfl⟩,
            (subtree_right_succ padding a f h j side).symm⟩

/-- Level-and-side positions enumerate exactly the completed subtrees of a parsed record. -/
theorem FailureRecord.completedSubtrees_mem_iff_level {α : Type*} (padding : α)
    (r : FailureRecord α) (f : TreeFailure α) (height : ℕ)
    (hparse : r.parse = some f) (haddress : r.address.length < height) (s : StoredSubtree α) :
    s ∈ f.completedSubtrees height ↔
      ∃ (level : ℕ) (side : Bool), failureSubtreePosition r level side ∧
        s = failureStoredSubtree padding r height level side := by
  have hr := (FailureRecord.parse_eq_some_iff r f).mp hparse
  subst r
  exact completedSubtrees_levels padding f height haddress s

end RangeAvoidance
