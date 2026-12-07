import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Newton.Realification
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.FractionEncoding

/-! # Clearing denominators in the interleaved Newton system -/

namespace PolynomialSystems

open Matrix Finset
open scoped Matrix BigOperators

/-- The product of the moment denominators is common to every Newton equation. -/
def newtonCommonDenominator {degree : ℕ} (moments : Fin (degree + 1) → GaussianFraction) : ℕ :=
  ∏ j, (moments j).denominator

/-- The product used to clear the Newton moment denominators is positive. -/
theorem newtonCommonDenominator_pos {degree : ℕ} (moments : Fin (degree + 1) → GaussianFraction) :
    0 < newtonCommonDenominator moments :=
  Finset.prod_pos fun j _ => (moments j).denominator_pos

/-- Lift one moment numerator to the common denominator by multiplying the other denominators. -/
def newtonMomentNumerator {degree : ℕ} (moments : Fin (degree + 1) → GaussianFraction)
    (j : Fin (degree + 1)) (imag : Bool) : ℤ :=
  (if imag then (moments j).imag else (moments j).real) *
    ((∏ k ∈ (Finset.univ.erase j), (moments k).denominator : ℕ) : ℤ)

private theorem newtonMomentNumerator_cast {degree : ℕ} (moments : Fin (degree + 1) →
    GaussianFraction)
    (j : Fin (degree + 1)) (imag : Bool) :
    (newtonMomentNumerator moments j imag : ℚ) =
      (newtonCommonDenominator moments : ℚ) *
        (if imag then (moments j).value.im else (moments j).value.re) := by
  have hpos : (0 : ℚ) < (moments j).denominator := by exact_mod_cast (moments j).denominator_pos
  rw [newtonCommonDenominator, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  cases imag <;>
    simp only [newtonMomentNumerator, Bool.false_eq_true, ite_false, ite_true, Int.cast_mul,
      Int.cast_natCast, Nat.cast_mul, GaussianFraction.value] <;> field_simp [hpos.ne']

/-- Extend a finite moment bank by zero beyond the degree of the Newton system. -/
def gaussianMomentStream {degree : ℕ} (moments : Fin (degree + 1) → GaussianFraction)
    (j : ℕ) : GaussianRational :=
  if h : j < degree + 1 then (moments ⟨j, h⟩).value else 0

/-- An integer row is the corresponding rational row multiplied by its index and the common
denominator. -/
def newtonIntegerEntry {degree : ℕ} (moments : Fin (degree + 1) → GaussianFraction)
    (row col : Fin (degree + 1)) (r c : Fin 2) : ℤ :=
  if row = col then
    if r = c then (max 1 row.val * newtonCommonDenominator moments : ℕ) else 0
  else if col < row then
    let j : Fin (degree + 1) := ⟨row.val - col.val, (Nat.sub_le _ _).trans_lt row.isLt⟩
    let imag := decide (r ≠ c)
    let a := (-1 : ℤ) ^ (row.val + col.val) * newtonMomentNumerator moments j imag
    if r.val = 0 ∧ r ≠ c then -a else a
  else 0

/-- The interleaved Newton matrix has integer entries and positive diagonal. -/
def newtonIntegerMatrix {degree : ℕ} (moments : Fin (degree + 1) → GaussianFraction) :
    Matrix (Fin ((degree + 1) * 2)) (Fin ((degree + 1) * 2)) ℤ :=
  fun i j =>
    let r := finProdFinEquiv.symm i
    let c := finProdFinEquiv.symm j
    newtonIntegerEntry moments r.1 c.1 r.2 c.2

private theorem newtonPowerCoordinate (u : GaussianRational) (i sgn : ℕ) :
    ((-1 : GaussianRational) ^ sgn * u / (i : GaussianRational)).re =
        (-1 : ℚ) ^ sgn * u.re / (i : ℚ) ∧
    ((-1 : GaussianRational) ^ sgn * u / (i : GaussianRational)).im =
        (-1 : ℚ) ^ sgn * u.im / (i : ℚ) := by
  let f := algebraMap ℚ GaussianRational
  have hsign : (-1 : GaussianRational) ^ sgn = f ((-1 : ℚ) ^ sgn) := by simp [f]
  have hc : (i : GaussianRational) = f (i : ℚ) := by simp [f]
  have e : f ((-1 : ℚ) ^ sgn) * u / f (i : ℚ) = f (((-1 : ℚ) ^ sgn) / i) * u := by
    rw [map_div₀ f, div_eq_mul_inv, div_eq_mul_inv]
    ring
  rw [hsign, hc, e]
  constructor
  · simp only [f, QuadraticAlgebra.re_mul, QuadraticAlgebra.algebraMap_re,
      QuadraticAlgebra.algebraMap_im, mul_zero, zero_mul, add_zero, div_eq_mul_inv]
    ring
  · simp only [f, QuadraticAlgebra.im_mul, QuadraticAlgebra.algebraMap_re,
      QuadraticAlgebra.algebraMap_im, zero_mul, add_zero, div_eq_mul_inv]
    ring

/-- The scaled integer entries give exactly the same two rational equations in each row. -/
theorem newtonIntegerEntry_cast {degree : ℕ} (moments : Fin (degree + 1) → GaussianFraction)
    (row col : Fin (degree + 1)) (r c : Fin 2) :
    (newtonIntegerEntry moments row col r c : ℚ) =
      (max 1 row.val * newtonCommonDenominator moments : ℕ) *
        gaussianMultiplicationEntry
          (newtonCoefficientMatrix (gaussianMomentStream moments) degree row col) r c := by
  by_cases h : col < row
  · have hre : row ≠ col := ne_of_gt h
    have hpos : 0 < row.val := by have := show col.val < row.val from h; omega
    have hn : (row.val : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
    have hr : max 1 row.val = row.val := max_eq_right (Nat.succ_le_of_lt hpos)
    let j : Fin (degree + 1) := ⟨row.val - col.val, (Nat.sub_le _ _).trans_lt row.isLt⟩
    have hj : row.val - col.val < degree + 1 := j.isLt
    have hm : gaussianMomentStream moments (row.val - col.val) = (moments j).value := by
      rw [gaussianMomentStream, dite_eq_left hj]
    rw [newtonCoefficientMatrix_below _ h, hm]
    have t := newtonPowerCoordinate (moments j).value row.val (row.val + col.val)
    simp only [newtonIntegerEntry, ite_eq_right hre, ite_eq_left h, gaussianMultiplicationEntry,
      t.1, t.2, hr, Nat.cast_mul]
    by_cases same : r = c
    · simp [same, newtonMomentNumerator_cast]
      field_simp [hn]
      ring
    · by_cases zr : r.val = 0
      · simp [same, zr, newtonMomentNumerator_cast]
        field_simp [hn]
        ring
      · simp [same, zr, newtonMomentNumerator_cast]
        field_simp [hn]
        ring
  · rw [newtonCoefficientMatrix_above _ (not_lt.mp h)]
    by_cases same : row = col
    · simp [newtonIntegerEntry, same, gaussianMultiplicationEntry,
        QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    · simp [newtonIntegerEntry, same, h, gaussianMultiplicationEntry]

end PolynomialSystems
