import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Real coordinates for Hermitian matrices

The diagonal records real entries. Below the diagonal we record real parts; the
transposed positions above it record imaginary parts of the lower entries.
-/

namespace CompactIncidence

variable {n : ℕ}

/-- Real diagonal and real/imaginary strict-lower entries, arranged in a square array. -/
def hermitianCoords (H : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then (H i i).re else if j < i then (H i j).re else (H j i).im

/-- Reconstruct a Hermitian matrix from its real coordinate array. -/
def hermitianMatrix (x : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if i = j then (x i i : ℂ) else
    if j < i then (x i j : ℂ) + (x j i : ℂ) * Complex.I
    else (x j i : ℂ) - (x i j : ℂ) * Complex.I

/-- Every recovered coordinate array is Hermitian. -/
theorem hermitianMatrix_isHermitian (x : Matrix (Fin n) (Fin n) ℝ) :
    (hermitianMatrix x).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  by_cases hij : i = j
  · subst j
    simp [hermitianMatrix]
  · by_cases hji : j < i
    · have hij' : ¬ i < j := not_lt_of_ge hji.le
      simp [hermitianMatrix, hij, (Ne.symm hij), hji, hij', sub_eq_add_neg]
    · have hij' : i < j := lt_of_le_of_ne (not_lt.mp hji) hij
      simp [hermitianMatrix, hij, (Ne.symm hij), hji, hij', sub_eq_add_neg]

/-- Recording recovered Hermitian coordinates recovers the real array. -/
theorem hermitianCoords_hermitianMatrix (x : Matrix (Fin n) (Fin n) ℝ) :
    hermitianCoords (hermitianMatrix x) = x := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [hermitianCoords, hermitianMatrix]
  · by_cases hji : j < i
    · simp [hermitianCoords, hermitianMatrix, hij, hji]
    · have hij' : i < j := lt_of_le_of_ne (not_lt.mp hji) hij
      simp [hermitianCoords, hermitianMatrix, hij, (Ne.symm hij), hji, hij']

/-- Reconstructing the recorded entries of a Hermitian matrix recovers the matrix. -/
theorem hermitianMatrix_hermitianCoords {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) : hermitianMatrix (hermitianCoords H) = H := by
  ext i j
  have hreal := congrArg Complex.re (hH.apply i j)
  have himag := congrArg Complex.im (hH.apply i j)
  simp only [Complex.star_def, Complex.conj_re, Complex.conj_im] at hreal himag
  by_cases hij : i = j
  · subst j
    apply Complex.ext
    · simp [hermitianMatrix, hermitianCoords]
    · have him : (H i i).im = 0 := by linarith
      simp [hermitianMatrix, him]
  · by_cases hji : j < i
    · have hij' : ¬ i < j := not_lt_of_ge hji.le
      apply Complex.ext <;>
        simp [hermitianMatrix, hermitianCoords, hij, (Ne.symm hij), hji, hij']
    · have hij' : i < j := lt_of_le_of_ne (not_lt.mp hji) hij
      apply Complex.ext <;>
        simp [hermitianMatrix, hermitianCoords, hij, (Ne.symm hij), hji, hij', hreal, himag]

end CompactIncidence
