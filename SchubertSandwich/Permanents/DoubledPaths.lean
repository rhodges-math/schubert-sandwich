import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! # Multiplicities on doubled paths

Each segment consists of two separately labelled edges. The target indegree two at an internal
vertex equates the forward counts of adjacent segments, leaving a binomial choice per segment.
-/

namespace Permanents

/-- The number of edges pointing forward in one doubled segment. -/
def forwardCount (directions : Bool × Bool) : ℕ :=
  directions.1.toNat + directions.2.toNat

/-- The labelled directions of a segment with a prescribed forward count. -/
abbrev ForwardPair (count : ℕ) := {directions : Bool × Bool // forwardCount directions = count}

/-- All segments of a doubled path have the same forward count. -/
abbrev DoubledPathPattern (segments count : ℕ) := Fin segments → ForwardPair count

/-- A segment with j forward edges has exactly choose(2,j) labelled orientations. -/
theorem card_forwardPair (count : ℕ) (hcount : count ≤ 2) :
    Fintype.card (ForwardPair count) = Nat.choose 2 count := by
  interval_cases count <;> decide

/-- The internal indegree equation forces adjacent segments to have the same forward count. -/
theorem doubledPath_internal_iff (previous next : Bool × Bool) :
    previous.1.toNat + previous.2.toNat + (!next.1).toNat + (!next.2).toNat = 2 ↔
      forwardCount previous = forwardCount next := by
  rcases previous with ⟨a, b⟩
  rcases next with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

end Permanents
