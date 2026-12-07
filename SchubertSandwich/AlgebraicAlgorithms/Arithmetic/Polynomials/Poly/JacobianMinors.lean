import SchubertSandwich.PolynomialSystems.Roadmaps.DeformationCriticalPoints
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.PivotRankCertificate

/-! # Polynomial degrees in a bordered Jacobian description -/

namespace PolynomialSystems

open MvPolynomial Matrix Finset

variable {K σ ι ι' κ : Type*} [CommRing K] {r : ℕ}

/-- The total degree of a polynomial determinant is bounded by the
number of rows times a common entry degree. -/
theorem totalDegree_det_mvPolynomial_le [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (MvPolynomial σ K)) {d : ℕ} (h : ∀ i j, (M i j).totalDegree ≤ d) :
    M.det.totalDegree ≤ Fintype.card ι * d := by
  classical
  rw [Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro perm _
  rw [Units.smul_def]
  refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans ?_)
  calc
    _ ≤ ∑ _i : ι, d := Finset.sum_le_sum fun i _ => h _ _
    _ = _ := by simp

end PolynomialSystems
