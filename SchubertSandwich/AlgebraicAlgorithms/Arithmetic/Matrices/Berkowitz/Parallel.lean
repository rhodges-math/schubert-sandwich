import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.Toeplitz
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Balanced.Products

/-! # Fixed-width padding for the balanced determinant product -/

namespace PolynomialSystems.Berkowitz

open Matrix RelativizedClasses
open scoped Matrix BigOperators

variable {R : Type*}

section Semiring

variable [Semiring R]

/-- Embed a rectangular matrix in the upper-left corner of a square with zero padding. -/
def zeroPadded {m k : ℕ} (N : ℕ) (A : Matrix (Fin m) (Fin k) R) :
    Matrix (Fin N) (Fin N) R := Matrix.of fun i j =>
  if hi : i.val < m then if hj : j.val < k then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0

private theorem sum_fin_truncate {N k : ℕ} (hk : k ≤ N) (f : Fin k → R) :
    (∑ i : Fin N, if hi : i.val < k then f ⟨i.val, hi⟩ else 0) = ∑ j : Fin k, f j := by
  let g (t : ℕ) : R := if ht : t < k then f ⟨t, ht⟩ else 0
  change (∑ i : Fin N, g i.val) = _
  have he : (∑ j : Fin k, f j) = ∑ j : Fin k, g j.val := by
    apply Finset.sum_congr rfl
    intro j _
    simp [g, j.isLt]
  rw [he, Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range]
  symm
  apply Finset.sum_subset (Finset.range_mono hk)
  intro i _ hi
  exact dite_eq_right (fun h => hi (Finset.mem_range.mpr h))

/-- Padding both operands to a common width preserves rectangular multiplication. -/
theorem zeroPadded_mul {m k l N : ℕ} (A : Matrix (Fin m) (Fin k) R)
    (B : Matrix (Fin k) (Fin l) R) (hk : k ≤ N) :
    zeroPadded N A * zeroPadded N B = zeroPadded N (A * B) := by
  ext i j
  by_cases hi : i.val < m
  · by_cases hj : j.val < l
    · let f (r : Fin k) := A ⟨i.val, hi⟩ r * B r ⟨j.val, hj⟩
      calc
        _ = ∑ t : Fin N, if ht : t.val < k then f ⟨t.val, ht⟩ else 0 := by
          rw [Matrix.mul_apply]
          apply Finset.sum_congr rfl
          intro t _
          by_cases ht : t.val < k <;> simp [zeroPadded, hi, hj, ht, f]
        _ = ∑ t : Fin k, f t := sum_fin_truncate hk f
        _ = _ := by simp [zeroPadded, hi, hj, Matrix.mul_apply, f]
    · simp [Matrix.mul_apply, zeroPadded, hj]
  · simp [Matrix.mul_apply, zeroPadded, hi]

end Semiring

section Ring

variable [CommRing R]

/-- The Toeplitz factors and the initial coefficient column, all padded to the same width. -/
noncomputable def paddedFactors (N : ℕ) : ∀ n, Matrix (Fin n) (Fin n) R →
    List (Matrix (Fin (N + 1)) (Fin (N + 1)) R)
  | 0, M => [zeroPadded (N + 1) (product 0 M)]
  | n + 1, M => zeroPadded (N + 1) (step M) :: paddedFactors N n (tail M)

/-- The padded product contains the same coefficient column. -/
theorem paddedFactors_prod {N n : ℕ} (M : Matrix (Fin n) (Fin n) R) (hn : n ≤ N) :
    (paddedFactors N n M).prod = zeroPadded (N + 1) (product n M) := by
  induction n with
  | zero => simp [paddedFactors]
  | succ n ih =>
    have hwidth : n + 1 ≤ N + 1 := by omega
    rw [paddedFactors, List.prod_cons, ih (tail M) (by omega), zeroPadded_mul _ _ hwidth, product]

/-- There are exactly n Toeplitz factors and one coefficient column. -/
theorem paddedFactors_length (N n : ℕ) (M : Matrix (Fin n) (Fin n) R) :
    (paddedFactors N n M).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [paddedFactors, ih (tail M)]

end Ring

end PolynomialSystems.Berkowitz
