import SchubertSandwich.Permanents.OrientationHeads

/-! # Invariance under choices within labelled parallel pairs

For each parallel pair the two forward bits affect indegrees only through their sum.
Keeping those sums and the remaining edge directions fixed preserves all target equations.
-/

noncomputable section

namespace Permanents

open scoped Classical BigOperators

variable {J O V : Type*} [Fintype J] [Fintype O] [DecidableEq V]

/-- The two directions of a labelled parallel pair, with false and true naming its edges. -/
def parallelDirections (direction : (J × Bool) ⊕ O → Bool) (pair : J) : Bool × Bool :=
  (direction (.inl (pair, false)), direction (.inl (pair, true)))

/-- Forward counts and the other directions determine every vertex's indegree. -/
theorem orientationIndegree_parallel_eq
    (endpoints : (J × Bool) ⊕ O → V × V)
    (hparallel : ∀ pair, endpoints (.inl (pair, false)) = endpoints (.inl (pair, true)))
    (left right : (J × Bool) ⊕ O → Bool)
    (hcounts : ∀ pair, forwardCount (parallelDirections left pair) =
      forwardCount (parallelDirections right pair))
    (houtside : ∀ edge, left (.inr edge) = right (.inr edge)) (vertex : V) :
    orientationIndegree endpoints left vertex = orientationIndegree endpoints right vertex := by
  unfold orientationIndegree
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  apply congrArg₂ Nat.add
  · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro pair _
    rw [Fintype.sum_bool, Fintype.sum_bool]
    have h := parallelHeadSum_eq (endpoints (.inl (pair, false)))
      (parallelDirections left pair) (parallelDirections right pair) (hcounts pair) vertex
    simp only [parallelDirections, orientationDestination, ← hparallel pair, Nat.add_comm] at h ⊢
    convert h using 1 <;> rfl
  · apply Finset.sum_congr rfl
    intro edge _
    simp only [orientationDestination, houtside edge]
    rfl

end Permanents
