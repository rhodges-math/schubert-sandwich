import SchubertSandwich.RangeAvoidance.UniformSemantics
import SchubertSandwich.RangeAvoidance.TreeLocal

/-!
# Iterative descent through a labeled binary tree

One descent step replaces a node by the child selected by the next address bit. After the address
is exhausted the state stays fixed, so the encoded traversal never grows.
-/

namespace RangeAvoidance

open Complexity
open LinearProgramming

/-- Take the next addressed child, preserving the state after the address is exhausted. -/
def descendStep {α : Type*} (D : α → α × α) (state : α × List Bool) : α × List Bool :=
  match state.2 with
  | [] => state
  | false :: rest => ((D state.1).1, rest)
  | true :: rest => ((D state.1).2, rest)

/-- Repeated addressed descent, with its remaining unconsumed path. -/
def descendRun {α : Type*} (D : α → α × α) (root : α) (path : List Bool) (rounds : ℕ) :
    α × List Bool := (descendStep D)^[rounds] (root, path)

/-- A descent step consumes a path bit or preserves an already empty path. -/
theorem descendStep_length_le {α : Type*} (D : α → α × α) (state : α × List Bool) :
    (descendStep D state).2.length ≤ state.2.length := by
  rcases state with ⟨root, path⟩
  cases path with
  | nil => exact le_rfl
  | cons bit rest => cases bit <;> exact Nat.le_succ _

/-- Appending one descent round applies the same local child-selection operation. -/
theorem descendRun_succ {α : Type*} (D : α → α × α) (root : α) (path : List Bool)
    (rounds : ℕ) : descendRun D root path (rounds + 1) =
      descendStep D (descendRun D root path rounds) := Function.iterate_succ_apply' _ _ _

/-- Consuming exactly the address length reaches the recursively specified subtree label. -/
theorem descendRun_full {α : Type*} (D : α → α × α) (root : α) (path : List Bool) :
    descendRun D root path path.length = (treeDescend D root path, []) := by
  induction path generalizing root with
  | nil => rfl
  | cons bit rest ih =>
      cases bit with
      | false =>
          simpa only [descendRun, List.length_cons, Function.iterate_succ_apply, descendStep,
            treeDescend] using ih (D root).1
      | true =>
          simpa only [descendRun, List.length_cons, Function.iterate_succ_apply, descendStep,
            treeDescend] using ih (D root).2

/-- Either fixed-width block of two concatenated words is its addressed component. -/
theorem blockOf_word_pair {m : ℕ} (left right : List.Vector Bool m) (turn : Bool) :
    blockOf m (left.val ++ right.val) (if turn then 1 else 0) =
      (if turn then right else left).val := by
  cases turn with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, blockOf, Nat.zero_mul, List.drop_zero]
      simpa only [left.property, List.append_assoc] using
        (List.take_append_length (l₁ := left.val)
          (l₂ := right.val ++ List.replicate m false))
  | true =>
      simp only [↓reduceIte, blockOf, Nat.one_mul]
      have hdrop : (left.val ++ right.val).drop m = right.val := by
        simpa only [left.property] using
          (List.drop_append_length (l₁ := left.val) (l₂ := right.val))
      rw [hdrop]
      exact fitTo_of_length right.property

end RangeAvoidance
