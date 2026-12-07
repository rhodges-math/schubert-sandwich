import SchubertSandwich.CompactIncidence.PositiveBranch
import SchubertSandwich.AnalyticNullSets.MatrixBinomial
import Mathlib.Analysis.Matrix.PosDef

/-! # Positivity of the binomial branch

Hermitian diagonalization transports the binomial series to its scalar values,
which are positive square roots. This proves positive definiteness of the branch's real part.
-/

namespace CompactIncidence

open AnalyticNullSets Matrix Unitary
open scoped Classical Matrix.Norms.Frobenius ComplexOrder

variable {n : ℕ}

/-- A diagonal square-root series is the diagonal matrix of positive scalar roots. -/
theorem binomialSqrt_diagonal_of_abs_lt_one {lam : Fin n → ℝ}
    (heigen : ∀ i, |lam i| < 1) :
    binomialSqrt (𝕜 := ℂ) (diagonal (fun i => (lam i : ℂ) ^ 2)) =
      diagonal (fun i => (Real.sqrt (1 - lam i ^ 2) : ℂ)) := by
  have hsquare : ∀ i, |lam i ^ 2| < 1 := by
    intro i
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [heigen i, abs_nonneg (lam i), sq_abs (lam i)]
  have hcomplex : ∀ i, ‖(lam i : ℂ) ^ 2‖ < 1 := by
    intro i
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [heigen i, abs_nonneg (lam i)]
  refine (binomialSqrt_diagonal _ hcomplex).trans ?_
  congr 1
  funext i
  have hcast : (lam i : ℂ) ^ 2 = ((lam i ^ 2 : ℝ) : ℂ) := by norm_cast
  rw [hcast, binomialSqrt_ofReal (hsquare i)]

/-- Hermitian diagonalization of the binomial series gives its positive scalar roots. -/
theorem positiveRoot_diagonalization {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) (hnorm : ‖H‖ < 1) :
    conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) (star hH.eigenvectorUnitary) (positiveRoot H) =
      diagonal (fun i => (Real.sqrt (1 - hH.eigenvalues i ^ 2) : ℂ)) := by
  let C := conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) (star hH.eigenvectorUnitary)
  have hcontinuous : Continuous C := C.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  have hconjugate : C H = diagonal (fun i => (hH.eigenvalues i : ℂ)) :=
    hH.conjStarAlgAut_star_eigenvectorUnitary
  have hconjugateSq : C (H ^ 2) = diagonal (fun i => (hH.eigenvalues i : ℂ) ^ 2) := by
    rw [map_pow, hconjugate, diagonal_pow]
    rfl
  have hmap := map_binomialSqrt C.toAlgEquiv.toAlgHom hcontinuous (norm_sq_lt_one hnorm)
  change C (positiveRoot H) = binomialSqrt (𝕜 := ℂ) (C (H ^ 2)) at hmap
  rw [hconjugateSq] at hmap
  exact hmap.trans (binomialSqrt_diagonal_of_abs_lt_one
    (fun i => (hermitian_eigenvalue_norm_le hH i).trans_lt hnorm))

/-- A square root diagonalized by the positive scalar roots is positive definite. -/
theorem positiveRoot_posDef_of_diagonalization {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) (heigen : ∀ i, |hH.eigenvalues i| < 1)
    (hdiag : conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) (star hH.eigenvectorUnitary)
      (positiveRoot H) =
        diagonal (fun i => (Real.sqrt (1 - hH.eigenvalues i ^ 2) : ℂ))) :
    (positiveRoot H).PosDef := by
  have hsquare : ∀ i, hH.eigenvalues i ^ 2 < 1 := by
    intro i
    have hbound := heigen i
    calc
      hH.eigenvalues i ^ 2 = |hH.eigenvalues i| ^ 2 := (sq_abs _).symm
      _ < 1 ^ 2 := (sq_lt_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mpr hbound
      _ = 1 := one_pow 2
  have hdiagPos : (diagonal (fun i => (Real.sqrt (1 - hH.eigenvalues i ^ 2) : ℂ))).PosDef := by
    apply posDef_diagonal_iff.mpr
    intro i
    have hpositive : 0 < Real.sqrt (1 - hH.eigenvalues i ^ 2) :=
      Real.sqrt_pos.mpr (by linarith [hsquare i])
    exact RCLike.pos_iff.mpr ⟨by simpa using hpositive, by simp⟩
  have hconjPos : ((star hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) * positiveRoot H *
      star (star hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)).PosDef := by
    have hpos := hdiagPos
    rw [← hdiag] at hpos
    simpa only [conjStarAlgAut_apply, coe_star] using hpos
  have hunit : IsUnit (star hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) := by
    simpa only [coe_star] using (isUnit_coe (U := star hH.eigenvectorUnitary))
  exact hunit.posDef_star_right_conjugate_iff.mp hconjPos

/-- A positive square root selects the binomial branch uniquely among unitary matrices. -/
theorem positiveBranch_unique_of_root {H G : Matrix (Fin n) (Fin n) ℂ}
    (hrootSq : positiveRoot H ^ 2 = 1 - H ^ 2) (hrootPos : (positiveRoot H).PosDef)
    (hG : G ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hpositive : (realHermitian G).PosDef) (himaginary : imaginaryHermitian G = H) :
    G = positiveBranch H := by
  have hcommAH : Commute (realHermitian G) H := by
    simpa only [himaginary] using unitary_real_imaginary_commute hG
  have hcommAS := binomialSqrt_commute_right (𝕜 := ℂ) (hcommAH.pow_right 2)
  change Commute (realHermitian G) (positiveRoot H) at hcommAS
  have hrealSq : realHermitian G ^ 2 = 1 - H ^ 2 := by
    have hsum := unitary_real_imaginary_sq hG
    rw [himaginary] at hsum
    exact eq_sub_of_add_eq hsum
  have hsquares : realHermitian G * realHermitian G = positiveRoot H * positiveRoot H := by
    simpa only [sq] using hrealSq.trans hrootSq.symm
  have hfactor : (realHermitian G - positiveRoot H) *
      (realHermitian G + positiveRoot H) = 0 := by
    calc
      _ = realHermitian G * realHermitian G - positiveRoot H * positiveRoot H := by
        rw [sub_mul, mul_add, mul_add, hcommAS.eq]
        abel
      _ = 0 := sub_eq_zero.mpr hsquares
  have hsumPositive := hpositive.add hrootPos
  have hzero : realHermitian G - positiveRoot H = 0 := by
    apply hsumPositive.isUnit.mul_right_cancel
    simpa only [zero_mul] using hfactor
  calc
    G = realHermitian G + Complex.I • H := by
      simpa only [himaginary] using (real_imaginary_decomposition G).symm
    _ = positiveRoot H + Complex.I • H := by rw [sub_eq_zero.mp hzero]
    _ = positiveBranch H := rfl

end CompactIncidence
