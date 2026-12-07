import SchubertSandwich.CompactIncidence.SchubertEuclideanDerivatives
import Mathlib.Analysis.Calculus.MeanValue
import Lean.Elab.Tactic.Omega

/-! # A common global Euclidean bound for the canonical maps

The dimension-dependent constant controls the coordinate and marker
differentials on the full source space. Global mean-value estimates also
control every neighborhood and translated lift.
-/

noncomputable section

namespace CompactIncidence

open Schubert.FinPermutation
open scoped Classical

/-- The common Euclidean constant `10^6 d²`. -/
def euclideanBound (d : ℕ) : NNReal := 10 ^ 6 * (d : NNReal) ^ 2

/-- The common nonnegative constant has the real-valued formula. -/
@[simp] theorem coe_euclideanBound (d : ℕ) :
    (euclideanBound d : ℝ) = 10 ^ 6 * (d : ℝ) ^ 2 := by
  simp only [euclideanBound, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat,
    NNReal.coe_natCast]

private theorem sqrt_nat_le_self (d : ℕ) : Real.sqrt (d : ℝ) ≤ d := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨Nat.cast_nonneg d, ?_⟩
  have hnat : d ≤ d ^ 2 := by simpa only [pow_two] using Nat.le_mul_self d
  exact_mod_cast hnat

private theorem coords_coefficient_le (d : ℕ) : 20 * (d : ℝ) ≤ euclideanBound d := by
  have hnat : d ≤ d ^ 2 := by simpa only [pow_two] using Nat.le_mul_self d
  have hsq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast hnat
  rw [coe_euclideanBound]
  norm_num
  nlinarith [sq_nonneg (d : ℝ)]

private theorem coords_second_coefficient_le (d : ℕ) :
    400 * (d : ℝ) * Real.sqrt (d : ℝ) ≤ euclideanBound d := by
  calc
    _ ≤ 400 * (d : ℝ) * (d : ℝ) :=
      mul_le_mul_of_nonneg_left (sqrt_nat_le_self d) (by positivity)
    _ ≤ euclideanBound d := by
      rw [coe_euclideanBound]
      norm_num
      nlinarith [sq_nonneg (d : ℝ)]

private theorem rank_le_dimension (n : ℕ) : (n : ℝ) ≤ ((2 * (n * n) : ℕ) : ℝ) := by
  have h : n ≤ 2 * (n * n) := by have := Nat.le_mul_self n; omega
  exact_mod_cast h

private theorem marker_coefficient_le (n : ℕ) :
    80 * (n : ℝ) * Real.sqrt ((2 * (n * n) : ℕ) : ℝ) ≤
      euclideanBound (2 * (n * n)) := by
  let d := 2 * (n * n)
  have hn : (n : ℝ) ≤ (d : ℝ) := rank_le_dimension n
  calc
    _ ≤ 80 * (d : ℝ) * Real.sqrt (d : ℝ) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hn (by norm_num)) (Real.sqrt_nonneg _)
    _ ≤ 80 * (d : ℝ) * (d : ℝ) :=
      mul_le_mul_of_nonneg_left (sqrt_nat_le_self d) (by positivity)
    _ ≤ euclideanBound d := by
      rw [coe_euclideanBound]
      norm_num
      nlinarith [sq_nonneg (d : ℝ)]

private theorem marker_second_coefficient_le (n : ℕ) :
    1600 * (n : ℝ) * ((2 * (n * n) : ℕ) : ℝ) ≤ euclideanBound (2 * (n * n)) := by
  let d := 2 * (n * n)
  calc
    _ ≤ 1600 * (d : ℝ) * (d : ℝ) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (rank_le_dimension n) (by norm_num)) (Nat.cast_nonneg d)
    _ ≤ euclideanBound d := by
      rw [coe_euclideanBound]
      norm_num
      nlinarith [sq_nonneg (d : ℝ)]

/-- The full canonical Euclidean coordinate derivative is globally bounded by `10^6 d²`. -/
theorem schubertEucCoords_deriv_norm_le {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : length w = length u + length v)
    (x : EuclideanSpace ℝ (Fin (2 * (n * n)))) :
    ‖fderiv ℝ (schubertEuclideanCoords u v w hbalanced) x‖ ≤
      euclideanBound (2 * (n * n)) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (NNReal.coe_nonneg _)
  intro a
  exact (norm_fderiv_schubertEucCoords_le u v w hbalanced x a).trans
    (mul_le_mul_of_nonneg_right (coords_coefficient_le _) (norm_nonneg a))

/-- The full canonical Euclidean marker derivative has the same global bound. -/
theorem schubertEucMarker_deriv_norm_le {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : length w = length u + length v)
    (x : EuclideanSpace ℝ (Fin (2 * (n * n)))) :
    ‖fderiv ℝ (schubertEuclideanMarker u v w hbalanced) x‖ ≤
      euclideanBound (2 * (n * n)) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (NNReal.coe_nonneg _)
  intro a
  exact (norm_fderiv_schubertEucMarker_le u v w hbalanced x a).trans
    (mul_le_mul_of_nonneg_right (marker_coefficient_le n) (norm_nonneg a))

/-- The full canonical Euclidean coordinate Hessian has the same global operator bound. -/
theorem schubertEucCoords_second_norm_le {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : length w = length u + length v)
    (x : EuclideanSpace ℝ (Fin (2 * (n * n)))) :
    ‖fderiv ℝ (fderiv ℝ (schubertEuclideanCoords u v w hbalanced)) x‖ ≤
      euclideanBound (2 * (n * n)) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (NNReal.coe_nonneg _)
  intro a
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg a))
  intro b
  exact (norm_second_schubertEucCoords_le u v w hbalanced x a b).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (coords_second_coefficient_le _) (norm_nonneg a))
      (norm_nonneg b))

/-- The full canonical Euclidean marker Hessian has the same global operator bound. -/
theorem schubertEucMarker_second_norm_le {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : length w = length u + length v)
    (x : EuclideanSpace ℝ (Fin (2 * (n * n)))) :
    ‖fderiv ℝ (fderiv ℝ (schubertEuclideanMarker u v w hbalanced)) x‖ ≤
      euclideanBound (2 * (n * n)) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (NNReal.coe_nonneg _)
  intro a
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg a))
  intro b
  exact (norm_second_schubertEucMarker_le u v w hbalanced x a b).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (marker_second_coefficient_le n) (norm_nonneg a))
      (norm_nonneg b))

/-- The canonical Euclidean branch marker is globally `10^6 d²`-Lipschitz. -/
theorem lipschitz_schubertEucMarker {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : length w = length u + length v) :
    LipschitzWith (euclideanBound (2 * (n * n))) (schubertEuclideanMarker u v w hbalanced) := by
  apply lipschitzWith_of_nnnorm_fderiv_le
    ((contDiff_schubertEuclideanMarker 1 u v w hbalanced).differentiable (by norm_num))
  intro x
  exact_mod_cast schubertEucMarker_deriv_norm_le u v w hbalanced x

/-- The full canonical Euclidean coordinate derivative is globally `10^6 d²`-Lipschitz. -/
theorem lipschitz_fderiv_schubertEucCoords {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : length w = length u + length v) :
    LipschitzWith (euclideanBound (2 * (n * n)))
      (fderiv ℝ (schubertEuclideanCoords u v w hbalanced)) := by
  have hdiff := ((contDiff_schubertEuclideanCoords 2 u v w hbalanced).fderiv_right
    (m := 1) (by norm_num)).differentiable (by norm_num)
  apply lipschitzWith_of_nnnorm_fderiv_le hdiff
  intro x
  exact_mod_cast schubertEucCoords_second_norm_le u v w hbalanced x

end CompactIncidence
