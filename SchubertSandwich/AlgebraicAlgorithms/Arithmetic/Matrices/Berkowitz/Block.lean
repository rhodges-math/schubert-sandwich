import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.Series

/-! # One Berkowitz coefficient step for a leading scalar block -/

noncomputable section

namespace PolynomialSystems.Berkowitz

open Matrix
open scoped BigOperators PowerSeries

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Assemble the leading scalar, off-diagonal row and column, and principal tail. -/
def block (a : R) (r c : ι → R) (M : Matrix ι ι R) :
    Matrix (Unit ⊕ ι) (Unit ⊕ ι) R :=
  Matrix.fromBlocks (fun _ _ => a) (fun _ j => r j) (fun i _ => c i) M

/-- The scalar row-action sequence used by the Berkowitz step. -/
def moment (r c : ι → R) (M : Matrix ι ι R) (k : ℕ) : R :=
  ((Matrix.of (fun (_ : Unit) j => r j) * M ^ k) *
    Matrix.of (fun i (_ : Unit) => c i)) () ()

/-- The entries of the first Toeplitz column, including the leading scalar sign. -/
def column (a : R) (r c : ι → R) (M : Matrix ι ι R) : ℕ → R
  | 0 => 1
  | 1 => -a
  | k + 2 => -moment r c M k

local notation "S" => R⟦X⟧
local notation "x" => (PowerSeries.X : S)

private def top (a : R) : Matrix Unit Unit S :=
  fun _ _ => 1 - x * PowerSeries.C a

private def row (r : ι → R) : Matrix Unit ι S := fun _ j => PowerSeries.C (r j)

private def col (c : ι → R) : Matrix ι Unit S := fun i _ => PowerSeries.C (c i)

omit [Fintype ι] in
private theorem pencil_block (a : R) (r c : ι → R) (M : Matrix ι ι R) :
    pencil (block a r c M) =
      Matrix.fromBlocks (top a) (-(x • row r)) (-(x • col c)) (pencil M) := by
  apply Matrix.ext
  intro i j
  cases i with
  | inl i =>
    cases i
    cases j with
    | inl j =>
      cases j
      simp [pencil, block, top, Matrix.fromBlocks_apply₁₁]
      rfl
    | inr j =>
      simp [pencil, block, row, Matrix.fromBlocks_apply₁₂]
      rfl
  | inr i =>
    cases j with
    | inl j =>
      cases j
      simp [pencil, block, col, Matrix.fromBlocks_apply₂₁]
      rfl
    | inr j =>
      simp [pencil, block, Matrix.one_apply, Matrix.fromBlocks_apply₂₂]
      rfl

private def momentSeries (r c : ι → R) (M : Matrix ι ι R) : S :=
  (row r * geometricInverse M * col c) () ()

private theorem coeff_momentSeries (r c : ι → R) (M : Matrix ι ι R) (k : ℕ) :
    PowerSeries.coeff k (momentSeries r c M) = moment r c M k := by
  unfold momentSeries moment
  simp only [Matrix.mul_apply, Matrix.of_apply, map_sum, col, row,
    PowerSeries.coeff_mul_C, PowerSeries.coeff_C_mul, geometricInverse, PowerSeries.coeff_mk]

private theorem series_column (a : R) (r c : ι → R) (M : Matrix ι ι R) :
    PowerSeries.mk (column a r c M) =
      1 - x * PowerSeries.C a - x ^ 2 * momentSeries r c M := by
  apply PowerSeries.ext
  intro k
  simp only [PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_X_pow_mul']
  rcases k with _ | _ | k
  · simp [column]
  · simp [column, PowerSeries.coeff_one]
  · have h : (2 : ℕ) ≤ k + 2 := by omega
    have he : k + 1 + 1 - 2 = k := by omega
    simp [column, PowerSeries.coeff_one, PowerSeries.coeff_X, h, he, coeff_momentSeries]

/-- The block determinant recurrence holds as a formal series over any commutative ring. -/
theorem block_charpolySeries (a : R) (r c : ι → R) (M : Matrix ι ι R) :
    ((block a r c M).charpolyRev : S) =
      PowerSeries.mk (column a r c M) * (M.charpolyRev : S) := by
  rw [← det_pencil, pencil_block, det_fromBlocks_of_leftInverse _ _ _ _ _
    (geometricInverse_mul_pencil M), det_pencil M]
  congr 1
  rw [Matrix.det_unique, series_column]
  have hm : -(x • row r) * geometricInverse M * -(x • col c) =
      x ^ 2 • (row r * geometricInverse M * col c) := by
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul,
      smul_neg, neg_neg, smul_smul, pow_two]
  rw [hm]
  rfl

/-- Coefficient k is the convolution of the signed column and the tail coefficients. -/
theorem block_charpolyRev_coeff (a : R) (r c : ι → R) (M : Matrix ι ι R) (k : ℕ) :
    (block a r c M).charpolyRev.coeff k =
      ∑ ij ∈ Finset.antidiagonal k, column a r c M ij.1 * M.charpolyRev.coeff ij.2 := by
  have h := congrArg (PowerSeries.coeff k) (block_charpolySeries a r c M)
  simpa only [Polynomial.coeff_coe, PowerSeries.coeff_mul, PowerSeries.coeff_mk] using h

end PolynomialSystems.Berkowitz
