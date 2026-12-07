import SchubertSandwich.AnalyticNullSets.BinomialMaps
import SchubertSandwich.AnalyticNullSets.BinomialScalar
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Topology.Instances.Matrix

/-! # Matrix entries of the binomial square-root series

The series on diagonal matrices is the diagonal of the scalar series. Hermitian
eigenvalues are bounded by the Frobenius matrix norm through the quasispectrum bound.
-/

namespace AnalyticNullSets

open Matrix
open scoped Classical Matrix.Norms.Frobenius

variable {ι : Type*} [Fintype ι]

/-- A diagonal matrix's binomial square root is the diagonal of its scalar series values. -/
theorem binomialSqrt_diagonal {n : ℕ} (d : Fin n → ℂ) (hd : ∀ i, ‖d i‖ < 1) :
    binomialSqrt (𝕜 := ℂ) (diagonal d) = diagonal (fun i => binomialSqrt (𝕜 := ℂ) (d i)) := by
  have hs : Summable (fun k : ℕ => fun i => Ring.choose (1 / 2 : ℂ) k * (-d i) ^ k) := by
    apply Pi.summable.mpr
    intro i
    simpa only [smul_eq_mul] using
      (binomialPower_summable_norm (1 / 2 : ℂ) (by simpa using hd i : ‖-d i‖ < 1)).of_norm
  have hterm : ∀ k : ℕ, Ring.choose (1 / 2 : ℂ) k • (-diagonal d) ^ k =
      diagonal (fun i => Ring.choose (1 / 2 : ℂ) k * (-d i) ^ k) := by
    intro k
    rw [diagonal_neg, diagonal_pow, ← diagonal_smul]
    rfl
  calc
    _ = ∑' k, diagonal (fun i => Ring.choose (1 / 2 : ℂ) k * (-d i) ^ k) := by
      rw [binomialSqrt, binomialPower_eq_tsum]
      exact tsum_congr hterm
    _ = diagonal (fun i => ∑' k, Ring.choose (1 / 2 : ℂ) k * (-d i) ^ k) := by
      rw [← Matrix.diagonal_tsum]
      congr 1
      funext i
      exact Pi.tsum_apply hs
    _ = _ := by
      congr 1
      funext i
      rw [binomialSqrt, binomialPower_eq_tsum]
      simp only [smul_eq_mul]

/-- Every eigenvalue of a Hermitian matrix is bounded by its Frobenius norm. -/
theorem hermitian_eigenvalue_norm_le {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (i : ι) :
    |hH.eigenvalues i| ≤ ‖H‖ := by
  have heigen := spectrum_subset_quasispectrum ℝ H (hH.eigenvalues_mem_spectrum_real i)
  simpa only [Real.norm_eq_abs] using quasispectrum.norm_le_norm_of_mem heigen

end AnalyticNullSets
