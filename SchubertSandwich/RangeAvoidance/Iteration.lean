import Mathlib.Data.Fintype.Vector
import Mathlib.Data.List.Lex
import Mathlib.Data.Bool.Basic
import Mathlib.Logic.Function.Iterate

/-!
# Iteration of a one-bit expanding map

Each transition replaces the state and emits one bit. Storing each new bit at the front records
the emitted bits in the reverse order needed to walk back from the final state.
-/

namespace RangeAvoidance

/-- Fixed-width Boolean words use the lexicographic order of their underlying bit lists. -/
instance bitWordLinearOrder (m : ℕ) : LinearOrder (List.Vector Bool m) :=
  inferInstanceAs (LinearOrder {bits : List Bool // bits.length = m})

/-- Replace the state and prepend the emitted bit to the accumulated output. -/
def iterationStep {α : Type*} (c : α → α × Bool) (state : α × List Bool) : α × List Bool :=
  let next := c state.1
  (next.1, next.2 :: state.2)

/-- Iterate the expanding map, retaining the final state and the reversed emitted bits. -/
def iterateData {α : Type*} (c : α → α × Bool) (start : α) (rounds : ℕ) : α × List Bool :=
  (iterationStep c)^[rounds] (start, [])

/-- With no transitions the state is unchanged and no bits have been emitted. -/
theorem iterateData_zero {α : Type*} (c : α → α × Bool) (start : α) :
    iterateData c start 0 = (start, []) := rfl

/-- The next transition prepends its emitted bit to the previous reversed output. -/
theorem iterateData_succ {α : Type*} (c : α → α × Bool) (start : α) (rounds : ℕ) :
    iterateData c start (rounds + 1) = iterationStep c (iterateData c start rounds) :=
  Function.iterate_succ_apply' _ _ _

/-- Exactly one output bit is retained for each transition. -/
theorem iterateData_length {α : Type*} (c : α → α × Bool) (start : α) (rounds : ℕ) :
    (iterateData c start rounds).2.length = rounds := by
  induction rounds with
  | zero => rfl
  | succ rounds ih =>
      rw [iterateData_succ]
      exact congrArg Nat.succ ih

/-- The state component follows iteration of the first projection of the expanding map. -/
theorem iterateData_state {α : Type*} (c : α → α × Bool) (start : α) (rounds : ℕ) :
    (iterateData c start rounds).1 = (fun state => (c state).1)^[rounds] start := by
  induction rounds with
  | zero => rfl
  | succ rounds ih =>
      rw [iterateData_succ, Function.iterate_succ_apply']
      exact congrArg (fun state => (c state).1) ih

/-- Iterating an m-bit state for m steps gives two m-bit output blocks. -/
def iteratedMap {m : ℕ}
    (c : List.Vector Bool m → List.Vector Bool m × Bool) (start : List.Vector Bool m) :
    List.Vector Bool m × List.Vector Bool m :=
  ((iterateData c start m).1, ⟨(iterateData c start m).2, iterateData_length c start m⟩)

/-- Equality of the iterated output is equality of the final state and all reversed bits. -/
theorem iteratedMap_eq_iff {m : ℕ}
    (c : List.Vector Bool m → List.Vector Bool m × Bool)
    (start state bits : List.Vector Bool m) :
    iteratedMap c start = (state, bits) ↔ iterateData c start m = (state, bits.val) := by
  constructor
  · intro h
    have hstate : (iteratedMap c start).1 = state := congrArg Prod.fst h
    exact Prod.ext hstate (congrArg (fun pair => pair.2.val) h)
  · intro h
    apply Prod.ext
    · have hstate : (iterateData c start m).1 = state := congrArg Prod.fst h
      exact hstate
    · apply Subtype.ext
      exact congrArg Prod.snd h

/-- Concatenating the two output blocks gives a bitstring of twice the state width. -/
theorem iteratedMap_length {m : ℕ}
    (c : List.Vector Bool m → List.Vector Bool m × Bool) (start : List.Vector Bool m) :
    ((iteratedMap c start).1.val ++ (iteratedMap c start).2.val).length = 2 * m := by
  rw [List.length_append, (iteratedMap c start).1.property, (iteratedMap c start).2.property]
  omega

end RangeAvoidance
