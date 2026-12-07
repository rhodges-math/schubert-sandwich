import SchubertSandwich.Permanents.Orientations
import SchubertSandwich.Permanents.DoubledPaths

/-! # Head counts depend on the counts in parallel segments

Splitting indegree into contributions from first and second endpoints exposes the two labelled
edges of each doubled segment. Exchanging their directions preserves every indegree.
-/

noncomputable section

namespace Permanents

open scoped Classical BigOperators

variable {V E : Type*} [Fintype E] [DecidableEq V]

/-- Every edge contributes its backward bit at the first end and its forward bit at the second. -/
theorem orientationIndegree_eq_end_sums (endpoints : E → V × V) (direction : E → Bool)
    (vertex : V) :
    orientationIndegree endpoints direction vertex =
      (∑ edge, if (endpoints edge).1 = vertex then (!direction edge).toNat else 0) +
        ∑ edge, if (endpoints edge).2 = vertex then (direction edge).toNat else 0 := by
  rw [← Finset.sum_add_distrib]
  unfold orientationIndegree
  apply Finset.sum_congr rfl
  intro edge _
  cases h : direction edge <;>
    by_cases hfirst : (endpoints edge).1 = vertex <;>
    by_cases hsecond : (endpoints edge).2 = vertex <;>
    simp only [orientationDestination, h, Bool.not_false, Bool.not_true,
      Bool.toNat_false, Bool.toNat_true, Bool.false_eq_true, hfirst, hsecond,
      ↓reduceIte, Nat.add_zero, Nat.zero_add]

omit [Fintype E] in
/-- The two head indicators of parallel edges depend only on their forward count. -/
theorem parallelHeadSum_eq (endpoints : V × V) (left right : Bool × Bool)
    (hcount : forwardCount left = forwardCount right) (vertex : V) :
    (if (if left.1 then endpoints.2 else endpoints.1) = vertex then (1 : ℕ) else 0) +
      (if (if left.2 then endpoints.2 else endpoints.1) = vertex then 1 else 0) =
    (if (if right.1 then endpoints.2 else endpoints.1) = vertex then 1 else 0) +
      (if (if right.2 then endpoints.2 else endpoints.1) = vertex then 1 else 0) := by
  rcases left with ⟨a, b⟩
  rcases right with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp_all only [forwardCount, Bool.toNat_false, Bool.toNat_true, Bool.false_eq_true,
      ↓reduceIte, Nat.add_zero, Nat.zero_add, Nat.reduceAdd]
  all_goals omega

end Permanents
