import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.NormNum

/-!
# Closed finite-matrix rank conditions

The rank of a finite matrix is lower semicontinuous in its entries.
Consequently the condition that its rank is at most a given integer is closed.

## Main results

* `isOpen_setOf_rank_ge` gives openness of a lower bound on matrix rank.
* `isClosed_setOf_rank_le` gives closedness of an upper bound on matrix rank.
-/

namespace Matrix

universe u v w

variable {𝕜 : Type u} [RCLike 𝕜] {m : Type v} {n : Type w}
  [Fintype m] [Fintype n] [DecidableEq n]

/-- A finite matrix having rank at least a fixed integer is an open condition. -/
theorem isOpen_setOf_rank_ge (k : ℕ) : IsOpen {A : Matrix m n 𝕜 | k ≤ A.rank} := by
  let φ : Matrix m n 𝕜 ≃ₗ[𝕜] (EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 m) :=
    Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap
  have hφ : Continuous φ := φ.toContinuousLinearEquiv.continuous
  have hrank (A : Matrix m n 𝕜) :
      (φ A : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 m).rank = (A.rank : Cardinal) := by
    change Module.rank 𝕜 (LinearMap.range (Matrix.toEuclideanLin A)) = _
    rw [← Module.finrank_eq_rank]
    congr 1
    exact (A.rank_eq_finrank_range_toLin (EuclideanSpace.basisFun m 𝕜).toBasis
      (EuclideanSpace.basisFun n 𝕜).toBasis).symm
  have heq : {A : Matrix m n 𝕜 | k ≤ A.rank} =
      φ ⁻¹' {f : EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 m |
        (k : Cardinal) ≤ (f : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 m).rank} := by
    ext A
    change k ≤ A.rank ↔ (k : Cardinal) ≤
      (φ A : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 m).rank
    rw [hrank]
    norm_cast
  rw [heq]
  exact (_root_.isOpen_setOfPred_nat_le_rank k).preimage hφ

/-- A finite matrix having rank at most a fixed integer is a closed condition. -/
theorem isClosed_setOf_rank_le (k : ℕ) : IsClosed {A : Matrix m n 𝕜 | A.rank ≤ k} := by
  have heq : {A : Matrix m n 𝕜 | A.rank ≤ k} =
      {A : Matrix m n 𝕜 | k + 1 ≤ A.rank}ᶜ := by
    ext A
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Nat.lt_succ_iff]
  rw [heq]
  exact (isOpen_setOf_rank_ge (𝕜 := 𝕜) (m := m) (n := n) (k + 1)).isClosed_compl

end Matrix
