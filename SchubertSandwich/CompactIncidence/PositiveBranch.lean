import SchubertSandwich.AnalyticNullSets.BinomialStar
import SchubertSandwich.CompactIncidence.TargetCoordinates
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.UnitaryGroup

/-! # The binomial positive-branch map

The real part is the binomial series for `sqrt(1-H²)`. Its square, adjoint and
commutation identities give a unitary matrix with imaginary Hermitian part exactly `H`.
-/

namespace CompactIncidence

open AnalyticNullSets Matrix
open scoped Classical Matrix.Norms.Frobenius

variable {n : ℕ}

/-- The binomial series for the Hermitian real part of the positive branch. -/
noncomputable def positiveRoot (H : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  binomialSqrt (𝕜 := ℂ) (H ^ 2)

/-- The positive-branch candidate defined by the binomial square-root series. -/
noncomputable def positiveBranch (H : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  positiveRoot H + Complex.I • H

/-- The Hermitian real part of a complex matrix. -/
noncomputable def realHermitian (G : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (1 / 2 : ℂ) • (G + star G)

/-- Squaring a matrix of norm less than one still gives norm less than one. -/
theorem norm_sq_lt_one {H : Matrix (Fin n) (Fin n) ℂ} (hH : ‖H‖ < 1) : ‖H ^ 2‖ < 1 := by
  exact (norm_pow_le' H (by norm_num : 0 < 2)).trans_lt (by nlinarith [norm_nonneg H])

/-- The binomial real part squares to exactly `1-H²` on the open unit ball. -/
theorem positiveRoot_sq {H : Matrix (Fin n) (Fin n) ℂ} (hH : ‖H‖ < 1) :
    positiveRoot H ^ 2 = 1 - H ^ 2 :=
  binomialSqrt_sq (norm_sq_lt_one hH)

/-- The binomial real part of a Hermitian matrix is Hermitian. -/
theorem positiveRoot_isHermitian {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) :
    (positiveRoot H).IsHermitian := by
  exact binomialSqrt_selfAdjoint (by rw [star_pow, hH.star_eq])

/-- The binomial real part commutes with its Hermitian argument. -/
theorem positiveRoot_commute (H : Matrix (Fin n) (Fin n) ℂ) : Commute H (positiveRoot H) :=
  binomialSqrt_commute_right ((Commute.refl H).pow_right 2)

/-- The binomial branch map is complex analytic on the open matrix unit ball. -/
theorem positiveBranch_analyticAt {H : Matrix (Fin n) (Fin n) ℂ} (hH : ‖H‖ < 1) :
    AnalyticAt ℂ positiveBranch H := by
  have hroot := (binomialSqrt_analyticAt (𝕜 := ℂ) (norm_sq_lt_one hH)).comp
    (f := fun X : Matrix (Fin n) (Fin n) ℂ => X ^ 2) (analyticAt_id.pow 2)
  exact hroot.fun_add (analyticAt_id.const_smul (c := Complex.I))

private theorem star_real_add_imag {S H : Matrix (Fin n) (Fin n) ℂ}
    (hS : S.IsHermitian) (hH : H.IsHermitian) :
    star (S + Complex.I • H) = S - Complex.I • H := by
  simpa only [sub_eq_add_neg] using
    (show star (S + Complex.I • H) = S + -(Complex.I • H) by
      simp [star_add, star_smul, hS.star_eq, hH.star_eq])

/-- The Hermitian square-root identity makes the binomial branch unitary. -/
theorem positiveBranch_mem_unitary_of_square {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) (hsq : positiveRoot H ^ 2 = 1 - H ^ 2) :
    positiveBranch H ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', positiveBranch,
    star_real_add_imag (positiveRoot_isHermitian hH) hH]
  have hcomm := (positiveRoot_commute H).eq
  rw [sq, sq] at hsq
  calc
    (positiveRoot H - Complex.I • H) * (positiveRoot H + Complex.I • H) =
        positiveRoot H * positiveRoot H + H * H := by
      simp only [sub_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
      rw [hcomm]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring_nf
      simp [Complex.I_sq]
    _ = 1 := by rw [hsq]; abel

/-- The binomial branch candidate is unitary on the Hermitian open Frobenius ball. -/
theorem positiveBranch_mem_unitary {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) (hnorm : ‖H‖ < 1) : positiveBranch H ∈ Matrix.unitaryGroup (Fin n) ℂ :=
  positiveBranch_mem_unitary_of_square hH (positiveRoot_sq hnorm)

/-- The imaginary Hermitian target projection is exactly the input to the branch map. -/
theorem imaginaryHermitian_positiveBranch {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) : imaginaryHermitian (positiveBranch H) = H := by
  rw [imaginaryHermitian_eq_smul, positiveBranch,
    star_real_add_imag (positiveRoot_isHermitian hH) hH]
  have hdiff : (positiveRoot H + Complex.I • H) - (positiveRoot H - Complex.I • H) =
      (2 * Complex.I) • H := by
    rw [mul_smul, two_smul]
    abel
  rw [hdiff, smul_smul, inv_mul_cancel₀ (by simp : (2 : ℂ) * Complex.I ≠ 0), one_smul]

/-- The real Hermitian part of the branch map is its binomial square-root series. -/
theorem realHermitian_positiveBranch {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) :
    realHermitian (positiveBranch H) = positiveRoot H := by
  rw [realHermitian, positiveBranch, star_real_add_imag (positiveRoot_isHermitian hH) hH]
  have hsum : (positiveRoot H + Complex.I • H) + (positiveRoot H - Complex.I • H) =
      positiveRoot H + positiveRoot H := by abel
  rw [hsum, smul_add, ← add_smul]
  norm_num

/-- The Hermitian real part of every matrix is Hermitian. -/
theorem realHermitian_isHermitian (G : Matrix (Fin n) (Fin n) ℂ) :
    (realHermitian G).IsHermitian := by
  change star ((1 / 2 : ℂ) • (G + star G)) = (1 / 2 : ℂ) • (G + star G)
  simp [star_smul, star_add, add_comm]

/-- Real and imaginary Hermitian parts reconstruct every complex matrix. -/
theorem real_imaginary_decomposition (G : Matrix (Fin n) (Fin n) ℂ) :
    realHermitian G + Complex.I • imaginaryHermitian G = G := by
  rw [realHermitian, imaginaryHermitian_eq_smul, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- The real and imaginary Hermitian parts of a unitary matrix commute. -/
theorem unitary_real_imaginary_commute {G : Matrix (Fin n) (Fin n) ℂ}
    (hG : G ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    Commute (realHermitian G) (imaginaryHermitian G) := by
  have hright := Matrix.mem_unitaryGroup_iff.mp hG
  have hleft := Matrix.mem_unitaryGroup_iff'.mp hG
  have hcomm : Commute G (star G) := hright.trans hleft.symm
  have hfirst := (Commute.refl G).sub_right hcomm
  have hsecond := hcomm.symm.sub_right (Commute.refl (star G))
  rw [realHermitian, imaginaryHermitian_eq_smul]
  exact ((hfirst.add_left hsecond).smul_left (1 / 2 : ℂ)).smul_right (2 * Complex.I)⁻¹

/-- The squares of the Hermitian parts of a unitary matrix sum to the identity. -/
theorem unitary_real_imaginary_sq {G : Matrix (Fin n) (Fin n) ℂ}
    (hG : G ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    realHermitian G ^ 2 + imaginaryHermitian G ^ 2 = 1 := by
  have hright := Matrix.mem_unitaryGroup_iff.mp hG
  have hleft := Matrix.mem_unitaryGroup_iff'.mp hG
  have hcoefficient : ((2 * Complex.I)⁻¹ : ℂ) * (2 * Complex.I)⁻¹ = -1 / 4 := by
    apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im, Complex.inv_re,
      Complex.inv_im, Complex.normSq_apply]
  rw [realHermitian, imaginaryHermitian_eq_smul]
  simp only [sq, smul_mul_smul_comm]
  rw [hcoefficient]
  simp only [add_mul, mul_add, sub_mul, mul_sub, hright, hleft]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

end CompactIncidence
