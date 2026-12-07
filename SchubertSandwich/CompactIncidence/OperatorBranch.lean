import SchubertSandwich.CompactIncidence.PositiveBranchUniqueness
import Mathlib.Analysis.Matrix.Order

/-! # The positive unitary branch on the operator unit ball

The Hermitian imaginary part has a smooth inverse on the full positive
unitary branch. The square-root series is independent of the choice of
matrix norm, and converges throughout the operator unit ball.
-/

noncomputable section

namespace CompactIncidence

open AnalyticNullSets Matrix Unitary

open scoped Matrix.Norms.Frobenius in
/-- The matrix square-root series defined with the Frobenius norm. -/
private def frobeniusBinomialSqrt {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :=
  binomialSqrt (𝕜 := ℂ) X

open scoped Matrix.Norms.Frobenius in
private theorem frobeniusBinomialSqrt_eq_tsum {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    frobeniusBinomialSqrt X = ∑' k : ℕ, Ring.choose (1 / 2 : ℂ) k • (-X) ^ k :=
  binomialPower_eq_tsum _ _

open scoped Classical Matrix.Norms.L2Operator ComplexOrder

variable {n : ℕ}

private theorem frobeniusBinomialSqrt_eq (X : Matrix (Fin n) (Fin n) ℂ) :
    frobeniusBinomialSqrt X = binomialSqrt (𝕜 := ℂ) X := by
  rw [frobeniusBinomialSqrt_eq_tsum, binomialSqrt, binomialPower_eq_tsum]

private theorem positiveRoot_eq_operator_series (H : Matrix (Fin n) (Fin n) ℂ) :
    positiveRoot H = binomialSqrt (𝕜 := ℂ) (H ^ 2) :=
  frobeniusBinomialSqrt_eq (H ^ 2)

/-- For a Hermitian matrix the operator norm bounds the absolute eigenvalues, and
is the norm of their finite coordinate vector. -/
theorem hermitian_operator_norm_eq {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) :
    ‖H‖ = ‖(RCLike.ofReal : ℝ → ℂ) ∘ hH.eigenvalues‖ := by
  have hc := congrArg norm hH.conjStarAlgAut_star_eigenvectorUnitary
  simpa only [conjStarAlgAut_apply, ← coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal] using hc

/-- The Hermitian square-root series has the asserted square on the operator unit ball. -/
theorem positiveRoot_sq_of_operator_norm_lt {H : Matrix (Fin n) (Fin n) ℂ}
    (hsmall : ‖H‖ < 1) : positiveRoot H ^ 2 = 1 - H ^ 2 := by
  rw [positiveRoot_eq_operator_series]
  apply binomialSqrt_sq
  exact (norm_pow_le' H (by norm_num : 0 < 2)).trans_lt (by nlinarith [norm_nonneg H])

/-- The square-root series is positive definite for a Hermitian operator of norm below one. -/
theorem positiveRoot_posDef_of_operator_norm_lt {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) (hsmall : ‖H‖ < 1) : (positiveRoot H).PosDef := by
  have heigen : ∀ i, |hH.eigenvalues i| < 1 := by
    rw [hermitian_operator_norm_eq hH] at hsmall
    have h := (pi_norm_lt_iff (x := (RCLike.ofReal : ℝ → ℂ) ∘ hH.eigenvalues) one_pos).mp hsmall
    simpa only [Function.comp_apply, RCLike.norm_ofReal, Real.norm_eq_abs] using h
  refine positiveRoot_posDef_of_diagonalization hH heigen ?_
  let C := conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) (star hH.eigenvectorUnitary)
  have hC : C H = diagonal (fun i => (hH.eigenvalues i : ℂ)) :=
    hH.conjStarAlgAut_star_eigenvectorUnitary
  have hcont : Continuous C := C.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  have hsquare : ‖H ^ 2‖ < 1 :=
    (norm_pow_le' H (by norm_num : 0 < 2)).trans_lt (by nlinarith [norm_nonneg H])
  have hmap := map_binomialSqrt C.toAlgEquiv.toAlgHom hcont hsquare
  change C (binomialSqrt (𝕜 := ℂ) (H ^ 2)) = binomialSqrt (𝕜 := ℂ) (C (H ^ 2)) at hmap
  rw [map_pow, hC, diagonal_pow] at hmap
  let D := diagonal (fun i => (hH.eigenvalues i : ℂ) ^ 2)
  change C (binomialSqrt (𝕜 := ℂ) (H ^ 2)) = binomialSqrt (𝕜 := ℂ) D at hmap
  rw [positiveRoot_eq_operator_series]
  exact hmap.trans ((frobeniusBinomialSqrt_eq D).symm.trans
    (binomialSqrt_diagonal_of_abs_lt_one heigen))

/-- The inverse branch is complex analytic on the operator unit ball. -/
theorem positiveBranch_analyticAt_opNorm_lt {H : Matrix (Fin n) (Fin n) ℂ}
    (hsmall : ‖H‖ < 1) : AnalyticAt ℂ positiveBranch H := by
  have hsquare : ‖H ^ 2‖ < 1 :=
    (norm_pow_le' H (by norm_num : 0 < 2)).trans_lt (by nlinarith [norm_nonneg H])
  have hroot := (binomialSqrt_analyticAt (𝕜 := ℂ) hsquare).comp
    (f := fun X : Matrix (Fin n) (Fin n) ℂ => X ^ 2) (analyticAt_id.pow 2)
  have hbranch := hroot.fun_add (analyticAt_id.const_smul (c := Complex.I))
  exact hbranch.congr (Filter.Eventually.of_forall fun U => by
    exact (congrArg (fun R => R + Complex.I • U) (positiveRoot_eq_operator_series U)).symm)

/-- Positive Hermitian real part puts the imaginary part of a unitary matrix
strictly inside the operator unit ball. -/
theorem imaginaryHermitian_opNorm_lt_of_posDef {G : Matrix (Fin n) (Fin n) ℂ}
    (hG : G ∈ unitaryGroup (Fin n) ℂ) (hS : (realHermitian G).PosDef) :
    ‖imaginaryHermitian G‖ < 1 := by
  let Y := imaginaryHermitian G
  let hY := imaginaryHermitian_isHermitian G
  let U := star hY.eigenvectorUnitary
  let C := conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) U
  have hc : C Y = diagonal (fun i => (hY.eigenvalues i : ℂ)) :=
    hY.conjStarAlgAut_star_eigenvectorUnitary
  have hsq : (1 - Y ^ 2).PosDef := by
    have h := PosDef.conjTranspose_mul_self (realHermitian G)
      (mulVec_injective_of_isUnit hS.isUnit)
    have h' : realHermitian G ^ 2 = 1 - Y ^ 2 :=
      eq_sub_of_add_eq (unitary_real_imaginary_sq hG)
    rw [← h', sq]
    simpa only [← star_eq_conjTranspose, hS.isHermitian.star_eq] using h
  have hpos : (C (1 - Y ^ 2)).PosDef := by
    change ((U : Matrix (Fin n) (Fin n) ℂ) * (1 - Y ^ 2) *
      star (U : Matrix (Fin n) (Fin n) ℂ)).PosDef
    exact isUnit_coe.posDef_star_right_conjugate_iff.mpr hsq
  have hcd : C (1 - Y ^ 2) =
      diagonal (fun i => 1 - (hY.eigenvalues i : ℂ) ^ 2) := by
    rw [map_sub, map_one, map_pow, hc, diagonal_pow, ← diagonal_one, ← diagonal_sub]
    rfl
  rw [hcd, posDef_diagonal_iff] at hpos
  change ‖Y‖ < 1
  rw [hermitian_operator_norm_eq hY]
  apply (pi_norm_lt_iff (x := (RCLike.ofReal : ℝ → ℂ) ∘ hY.eigenvalues) one_pos).mpr
  intro i
  have hi : (0 : ℂ) < ((1 - hY.eigenvalues i ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact hpos i
  have hrsq : 0 < 1 - hY.eigenvalues i ^ 2 := by exact_mod_cast hi
  rw [Function.comp_apply, RCLike.norm_ofReal]
  exact (sq_lt_sq₀ (abs_nonneg _) zero_le_one).mp (by nlinarith [sq_abs (hY.eigenvalues i)])

/-- The Hermitian imaginary part and the analytic square-root formula are
inverse on the positive branch and the open Hermitian operator unit ball. -/
theorem hermitianInverse_spec (n : ℕ) :
    (∀ H : Matrix (Fin n) (Fin n) ℂ, H.IsHermitian → ‖H‖ < 1 →
      positiveBranch H = positiveRoot H + Complex.I • H ∧
        positiveRoot H ^ 2 = 1 - H ^ 2 ∧ (positiveRoot H).PosDef ∧
        positiveBranch H ∈ unitaryGroup (Fin n) ℂ ∧
        (realHermitian (positiveBranch H)).PosDef ∧
        imaginaryHermitian (positiveBranch H) = H ∧ AnalyticAt ℂ positiveBranch H) ∧
    (∀ G : Matrix (Fin n) (Fin n) ℂ, G ∈ unitaryGroup (Fin n) ℂ → (realHermitian G).PosDef →
      ‖imaginaryHermitian G‖ < 1 ∧ positiveBranch (imaginaryHermitian G) = G) := by
  constructor
  · intro H hH hnorm
    have hsq := positiveRoot_sq_of_operator_norm_lt hnorm
    have hpos := positiveRoot_posDef_of_operator_norm_lt hH hnorm
    exact ⟨rfl, hsq, hpos, positiveBranch_mem_unitary_of_square hH hsq,
      by rw [realHermitian_positiveBranch hH]; exact hpos, imaginaryHermitian_positiveBranch hH,
      positiveBranch_analyticAt_opNorm_lt hnorm⟩
  · intro G hG hpositive
    have hnorm := imaginaryHermitian_opNorm_lt_of_posDef hG hpositive
    exact ⟨hnorm, (positiveBranch_unique_of_root (positiveRoot_sq_of_operator_norm_lt hnorm)
      (positiveRoot_posDef_of_operator_norm_lt (imaginaryHermitian_isHermitian G) hnorm)
      hG hpositive rfl).symm⟩

end CompactIncidence
