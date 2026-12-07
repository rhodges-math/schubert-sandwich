import SchubertSandwich.LinearProgramming.Matrix.Gram
import Mathlib.Data.Finset.Max

/-!
# The first free coordinate of rational row reduction

The first dependent column of a transposed integer matrix is detected by its Gram prefixes.
Bordered determinants recover the preceding coefficients. The distinguished free coordinate
is one and all later coordinates are zero, as in the first free-coordinate solution of RREF.
-/

open Matrix
open scoped BigOperators

namespace LinearProgramming

variable {R : Type*} [CommRing R]

/-- Prefix positions whose added row makes the Gram determinant zero. -/
def dependentRowPrefixes [DecidableEq R] (B : ℕ → ℕ → R) (d : ℕ) : Finset ℕ :=
  (Finset.range d).filter fun k => leadMinor (gram B d) (k + 1) = 0

/-- The first dependent row position, with the dimension as sentinel when none exists. -/
def firstDependentRow [DecidableEq R] (B : ℕ → ℕ → R) (d : ℕ) : ℕ :=
  if h : (dependentRowPrefixes B d).Nonempty then (dependentRowPrefixes B d).min' h else d

/-- A Gram prefix bordered by the next row's correlations and a coordinate selector. -/
def rowRelationBorder (B : ℕ → ℕ → R) (d k i : ℕ) (a b : ℕ) : R :=
  if a < k then
    if b < k then gram B d a b else if b = k then gram B d a k else 0
  else if a = k ∧ b < k then if b = i then 1 else 0 else 0

/-- Integer numerators of a first-free relation, with its Gram determinant as denominator. -/
def rowRelationNumerator (B : ℕ → ℕ → R) (d k i : ℕ) : R :=
  if i < k then leadMinor (rowRelationBorder B d k i) (k + 1)
  else if i = k then leadMinor (gram B d) k else 0

/-- The exact rational first-free relation given by the Gram-border formula. -/
def firstFreeVector (B : ℕ → ℕ → ℚ) (d : ℕ) : Fin d → ℚ := fun i =>
  rowRelationNumerator B d (firstDependentRow B d) i /
    leadMinor (gram B d) (firstDependentRow B d)

/-- A dependent-prefix position is within the active dimension and has zero new Gram minor. -/
theorem mem_dependentRowPrefixes [DecidableEq R] {B : ℕ → ℕ → R} {d k : ℕ} :
    k ∈ dependentRowPrefixes B d ↔ k < d ∧ leadMinor (gram B d) (k + 1) = 0 := by
  simp only [dependentRowPrefixes, Finset.mem_filter, Finset.mem_range]

/-- The selected position never exceeds the active dimension. -/
theorem firstDependentRow_le [DecidableEq R] (B : ℕ → ℕ → R) (d : ℕ) :
    firstDependentRow B d ≤ d := by
  unfold firstDependentRow
  split_ifs with h
  · exact (mem_dependentRowPrefixes.mp (Finset.min'_mem _ h)).1.le
  · exact le_rfl

/-- Whenever a dependent prefix exists, the selected position is its first member. -/
theorem firstDependentRow_mem [DecidableEq R] {B : ℕ → ℕ → R} {d : ℕ}
    (h : (dependentRowPrefixes B d).Nonempty) :
    firstDependentRow B d ∈ dependentRowPrefixes B d := by
  simp only [firstDependentRow, dite_eq_left h]
  exact Finset.min'_mem _ h

/-- Every earlier prefix is nonsingular. -/
theorem firstDependentRow_prefix_ne_zero [DecidableEq R] [Nontrivial R]
    (B : ℕ → ℕ → R) (d : ℕ) {k : ℕ}
    (hk : k ≤ firstDependentRow B d) : leadMinor (gram B d) k ≠ 0 := by
  cases k with
  | zero => simp only [leadMinor_zero, ne_eq, one_ne_zero, not_false_eq_true]
  | succ k =>
    intro hzero
    have hkd : k < d := by have := firstDependentRow_le B d; omega
    have hmem : k ∈ dependentRowPrefixes B d := mem_dependentRowPrefixes.mpr ⟨hkd, hzero⟩
    have hne : (dependentRowPrefixes B d).Nonempty := ⟨k, hmem⟩
    have hmin : firstDependentRow B d ≤ k := by
      simpa only [firstDependentRow, dite_eq_left hne] using Finset.min'_le _ k hmem
    omega

/-- A relation numerator vanishes after its distinguished free coordinate. -/
theorem rowRelationNumerator_eq_zero_of_lt {B : ℕ → ℕ → R} {d k i : ℕ} (hki : k < i) :
    rowRelationNumerator B d k i = 0 := by
  simp only [rowRelationNumerator, ite_eq_right (by omega : ¬ i < k),
    ite_eq_right (by omega : i ≠ k)]

/-- The distinguished numerator is the preceding nonsingular Gram determinant. -/
theorem rowRelationNumerator_self (B : ℕ → ℕ → R) (d k : ℕ) :
    rowRelationNumerator B d k k = leadMinor (gram B d) k := by
  simp only [rowRelationNumerator, lt_self_iff_false, ite_false, ite_true]

/-- The full row Gram matrix is the matrix times its transpose. -/
theorem gram_matrix_eq (B : ℕ → ℕ → R) (d : ℕ) :
    (Matrix.of fun i j : Fin d => gram B d i j) =
      (Matrix.of fun i j : Fin d => B i j) *
        (Matrix.of fun i j : Fin d => B i j)ᵀ := by
  ext i j
  rfl

/-- The full row Gram determinant is the square of the original determinant. -/
theorem leadMinor_gram_self_eq_det_sq (B : ℕ → ℕ → R) (d : ℕ) :
    leadMinor (gram B d) d = (Matrix.of fun i j : Fin d => B i j).det ^ 2 := by
  change (Matrix.of fun i j : Fin d => gram B d i j).det = _
  rw [gram_matrix_eq, Matrix.det_mul, Matrix.det_transpose, pow_two]

/-- A singular positive-dimensional square matrix has a dependent row prefix. -/
theorem dependentRowPrefixes_nonempty [DecidableEq R]
    {B : ℕ → ℕ → R} {d : ℕ} (hd : 0 < d)
    (hdet : (Matrix.of fun i j : Fin d => B i j).det = 0) :
    (dependentRowPrefixes B d).Nonempty := by
  refine ⟨d - 1, mem_dependentRowPrefixes.mpr ⟨by omega, ?_⟩⟩
  rw [show d - 1 + 1 = d by omega, leadMinor_gram_self_eq_det_sq, hdet]
  simp

/-- For a singular matrix the distinguished free coordinate is inside the active dimension. -/
theorem firstDependentRow_lt_of_det_eq_zero [DecidableEq R]
    {B : ℕ → ℕ → R} {d : ℕ} (hd : 0 < d)
    (hdet : (Matrix.of fun i j : Fin d => B i j).det = 0) :
    firstDependentRow B d < d :=
  (mem_dependentRowPrefixes.mp
    (firstDependentRow_mem (dependentRowPrefixes_nonempty hd hdet))).1

/-- The first-free vector has its distinguished coordinate exactly one. -/
theorem firstFreeVector_first {B : ℕ → ℕ → ℚ} {d : ℕ}
    (hfree : firstDependentRow B d < d) :
    firstFreeVector B d ⟨firstDependentRow B d, hfree⟩ = 1 := by
  change rowRelationNumerator B d (firstDependentRow B d) (firstDependentRow B d) /
      leadMinor (gram B d) (firstDependentRow B d) = 1
  rw [rowRelationNumerator_self]
  exact div_self (firstDependentRow_prefix_ne_zero B d le_rfl)

/-- Every coordinate after the first free coordinate is zero. -/
theorem firstFreeVector_eq_zero_of_lt {B : ℕ → ℕ → ℚ} {d : ℕ} {i : Fin d}
    (hi : firstDependentRow B d < i.val) : firstFreeVector B d i = 0 := by
  simp only [firstFreeVector, rowRelationNumerator_eq_zero_of_lt hi, zero_div]

end LinearProgramming
