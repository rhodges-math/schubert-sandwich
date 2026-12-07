import SchubertSandwich.Permanents.Permanent
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Interval rows and vertex demands

Each graph vertex reserves its prescribed number of places for edge rows.
The left demands are one, and the right demands are their degrees minus one.
-/

open Matrix
open scoped BigOperators

namespace Permanents

/-- Each row has order-convex true support; empty rows are allowed. -/
def IsIntervalMatrix {ι κ : Type*} [Preorder κ] (A : Matrix ι κ Bool) : Prop :=
  ∀ i a b c, a ≤ b → b ≤ c → A i a = true → A i c = true → A i b = true

/-- An edge is a true entry of a bipartite adjacency matrix. -/
abbrev Edge {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) :=
  {ij : Fin n × Fin n // A ij.1 ij.2 = true}

/-- The number of incident edges at a left vertex. -/
def leftDegree {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) (i : Fin n) : ℕ :=
  ∑ j, if A i j then 1 else 0

/-- The number of true entries in the adjacency matrix. -/
def edgeCount {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) : ℕ := ∑ i, leftDegree A i

/-- The numerical edge count agrees with the edge subtype. -/
theorem edgeCount_eq_card {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) :
    edgeCount A = Fintype.card (Edge A) := by
  classical
  rw [Fintype.card_subtype]
  unfold edgeCount leftDegree
  rw [← Fintype.sum_prod_type
    (fun ij : Fin n × Fin n => if A ij.1 ij.2 then (1 : ℕ) else 0)]
  rw [Finset.sum_boole]
  simp only [Nat.cast_id]

end Permanents
