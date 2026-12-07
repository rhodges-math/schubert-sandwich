import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Rational.Pi
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Fraction.ProductBank

/-! # Integer fraction words for the finite Machin normalization series -/

namespace PolynomialSystems

open Finset
open scoped BigOperators

/-- One weighted term of the rational arctangent series, retaining its factored denominator. -/
def machinFractionTerm (base : ℕ) (hb : 0 < base) (weight : ℤ) (terms j : ℕ) : GaussianFraction :=
  if j < terms then
    ⟨weight * (-1) ^ j, 0, (2 * j + 1) * base ^ (2 * j + 1),
      Nat.mul_pos (by omega) (Nat.pow_pos hb)⟩
  else GaussianFraction.ofInt 0 0

private def machinRationalTerm (base : ℕ) (weight : ℤ) (terms j : ℕ) : ℚ :=
  if j < terms then (weight : ℚ) * (((-1 : ℚ) ^ j * (1 / (base : ℚ)) ^ (2 * j + 1)) /
      (2 * (j : ℚ) + 1)) else 0

/-- Each Gaussian fraction has the intended real value and zero imaginary value. -/
theorem machinFractionTerm_value (base : ℕ) (hb : 0 < base) (weight : ℤ) (terms j : ℕ) :
    (machinFractionTerm base hb weight terms j).value =
      algebraMap ℚ GaussianRational (machinRationalTerm base weight terms j) := by
  by_cases h : j < terms
  · rw [machinFractionTerm, machinRationalTerm, ite_eq_left h, ite_eq_left h]
    apply QuadraticAlgebra.ext
    · simp only [GaussianFraction.value, QuadraticAlgebra.algebraMap_re, Int.cast_mul, Int.cast_pow,
        Int.cast_neg, Int.cast_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add,
        Nat.cast_one, one_div_pow]
      field_simp
    · simp only [GaussianFraction.value, QuadraticAlgebra.algebraMap_im, Int.cast_zero, zero_div]
  · apply QuadraticAlgebra.ext <;>
      simp [machinFractionTerm, machinRationalTerm, h, GaussianFraction.value_ofInt,
        QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero]

/-- Use a power-of-two number of input slots and leave spare terms as zero over one. -/
def machinFractionSum (base : ℕ) (hb : 0 < base) (weight : ℤ) (terms t : ℕ) : GaussianFraction :=
  GaussianFraction.sumBank fun j : Fin (2 ^ t) => machinFractionTerm base hb weight terms j.val

/-- The two Machin series are added with their signed weights already applied. -/
def machinPiFraction (terms t : ℕ) : GaussianFraction :=
  (machinFractionSum 5 (by decide) 16 terms t).add (machinFractionSum 239 (by decide) (-4) terms t)

private theorem machinFractionSum_value (base : ℕ) (hb : 0 < base) (weight : ℤ) (terms t : ℕ)
    (h : terms ≤ 2 ^ t) :
    (machinFractionSum base hb weight terms t).value = algebraMap ℚ GaussianRational
      ((weight : ℚ) * ∑ j ∈ Finset.range terms, (-1) ^ j * (1 / (base : ℚ)) ^ (2 * j + 1) /
        (2 * (j : ℚ) + 1)) := by
  unfold machinFractionSum
  rw [GaussianFraction.value_sumBank]
  simp only [machinFractionTerm_value]
  rw [← map_sum, Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  congr 1
  calc
    _ = ∑ j ∈ Finset.range terms, machinRationalTerm base weight terms j := by
      symm
      apply Finset.sum_subset (Finset.range_mono h)
      intro j _ hj
      have hn : ¬j < terms := fun h => hj (Finset.mem_range.mpr h)
      rw [machinRationalTerm, ite_eq_right hn]
    _ = _ := Finset.sum_congr rfl fun j hj => by simp [machinRationalTerm, Finset.mem_range.mp hj]

/-- The shared-denominator arithmetic realizes the exact rational Machin approximation. -/
theorem machinPiFraction_value (terms t : ℕ) (h : terms ≤ 2 ^ t) :
    (machinPiFraction terms t).value = algebraMap ℚ GaussianRational (rationalPiApproximation
      terms) := by
  rw [machinPiFraction, GaussianFraction.value_add, machinFractionSum_value _ _ _ _ _ h,
    machinFractionSum_value _ _ _ _ _ h, ← map_add]
  simp only [rationalPiApproximation, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, neg_mul,
    sub_eq_add_neg]

/-- The largest arctangent word is bounded by the degree of its denominator power. -/
theorem machinFractionTerm_fits {base : ℕ} (hb : 0 < base) (hbase : base ≤ 2 ^ 8)
    {weight : ℤ} (hweight : weight.natAbs ≤ 16) (terms j : ℕ) :
    (machinFractionTerm base hb weight terms j).Fits (9 * (2 * terms + 1) + 4) := by
  by_cases h : j < terms
  · rw [machinFractionTerm, ite_eq_left h]
    constructor
    · change (weight * (-1) ^ j).natAbs + 0 ≤ _
      rw [Nat.add_zero, Int.natAbs_mul, Int.natAbs_pow, show (-1 : ℤ).natAbs = 1 from rfl,
        one_pow, mul_one]
      exact hweight.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.le_add_left 4 _))
    · change (2 * j + 1) * base ^ (2 * j + 1) ≤ _
      have hj : 2 * j + 1 ≤ 2 * terms + 1 := by omega
      calc
        _ ≤ 2 ^ (2 * j + 1) * (2 ^ 8) ^ (2 * j + 1) :=
          Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hbase _)
        _ = 2 ^ (9 * (2 * j + 1)) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          ring
        _ ≤ _ := Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left _ hj).trans
          (Nat.le_add_right _ _))
  · rw [machinFractionTerm, ite_eq_right h]
    simp only [GaussianFraction.Fits, GaussianFraction.ofInt, Int.natAbs_zero, zero_add,
      zero_le, true_and]
    exact Nat.two_pow_pos _

end PolynomialSystems
