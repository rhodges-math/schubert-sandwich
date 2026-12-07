import SchubertSandwich.PolynomialSystems.Elimination.DiagonalMomentPolynomials
import SchubertSandwich.PolynomialSystems.Elimination.GeneralizedVandermonde
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # A diagonal moment-gradient minor factors into separate coordinate powers -/

namespace PolynomialSystems

open MvPolynomial Matrix
open scoped Classical

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- A maximal gradient minor for a chosen list of columns. -/
noncomputable def gradientMinor {K : Type*} [CommRing K]
    (p : ι → MvPolynomial (Fin n) K) (column : ι ↪ Fin n) : MvPolynomial (Fin n) K :=
  (Matrix.of fun i j => pderiv (column j) (p i)).det

/-- The minor agrees with the determinant in any chosen decidable equality on
the row and column indices. -/
theorem gradientMinor_eq_det {K : Type*} [CommRing K] [DecidableEq ι]
    (p : ι → MvPolynomial (Fin n) K) (column : ι ↪ Fin n) :
    gradientMinor p column = (Matrix.of fun i j => pderiv (column j) (p i)).det := by
  unfold gradientMinor
  exact congrArg (fun s : DecidableEq ι => @Matrix.det ι s _ _ _
    (Matrix.of fun i j => pderiv (column j) (p i))) (Subsingleton.elim _ _)

/-- A gradient minor of the diagonal moment family is a product of coordinate powers
times a single nonzero scalar. -/
theorem diagonalMomentGradient_minor (d : ℕ) (hd : 0 < d) (a : ι → ℝ)
    (ha : ∀ i, 0 < a i) (haInj : Function.Injective a) (column : ι ↪ Fin n) :
    ∃ b : ℂ, b ≠ 0 ∧
      gradientMinor (fun i => diagonalMomentConstraint d (a i : ℂ)) column =
        C b * ∏ j, (X (column j) : MvPolynomial (Fin n) ℂ) ^ (d - 1) := by
  classical
  let V : Matrix ι ι ℂ := Matrix.of fun i j => (a i : ℂ) ^ ((column j).val + 1)
  let D : ι → MvPolynomial (Fin n) ℂ := fun j => C (d : ℂ) * X (column j) ^ (d - 1)
  let M : Matrix ι ι (MvPolynomial (Fin n) ℂ) :=
    Matrix.of fun i j => pderiv (column j) (diagonalMomentConstraint d (a i : ℂ))
  have hV : V.det ≠ 0 := det_powerMatrix_ne_zero a _ ha haInj
    (fun i j h => column.injective (Fin.ext (Nat.add_right_cancel h)))
  have hM : M = (V.map C) * Matrix.diagonal D := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_diagonal, Matrix.map_apply]
    change pderiv (column j) (diagonalMomentConstraint d (a i : ℂ)) =
      C ((a i : ℂ) ^ ((column j).val + 1)) * (C (d : ℂ) * X (column j) ^ (d - 1))
    rw [pderiv_diagonalMomentConstraint, map_mul]
    ac_rfl
  let b := V.det * (d : ℂ) ^ Fintype.card ι
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  refine ⟨b, mul_ne_zero hV (pow_ne_zero _ hd0), ?_⟩
  change M.det = _
  rw [hM, Matrix.det_mul, Matrix.det_diagonal, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det C V]
  simp only [D, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← map_pow, b, map_mul,
    mul_assoc]

end PolynomialSystems
