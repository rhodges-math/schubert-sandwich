
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Init.Data.Int.Bitwise.Lemmas

/-! # Exact signed division from a scaled geometric reciprocal -/

namespace PolynomialSystems

open Finset

/-- A floor of an approximation accurate to less than one is adjusted by
testing its adjacent integer multiples of the positive divisor. -/
def correctGeometricQuotient (dividend divisor approximation : ℤ) : ℤ :=
  if dividend < approximation * divisor then approximation - 1 else
    if (approximation + 1) * divisor ≤ dividend then approximation + 1 else approximation

private theorem floor_intRatio (a b : ℤ) (hb : 0 ≤ b) :
    ⌊(a : ℝ) / b⌋ = a / b := by
  have hcast : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb
  rw [← hcast]
  rw [show (a : ℝ) / ((b.toNat : ℤ) : ℝ) =
    (↑((a : ℚ) / (b.toNat : ℚ)) : ℝ) from by push_cast; rfl]
  rw [Rat.floor_cast, Rat.floor_intCast_div_natCast]

/-- The two comparisons recover the exact quotient from any real
approximation with error strictly below one. -/
theorem correctGeometricQuotient_eq (a b : ℤ) (hb : 0 < b) {x : ℝ}
    (hx : |x - (a : ℝ) / b| < 1) :
    correctGeometricQuotient a b ⌊x⌋ = a / b := by
  rw [← floor_intRatio a b hb.le, eq_comm]
  apply Int.floor_eq_iff.mpr
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  let q := ⌊x⌋
  have hlo : (q : ℝ) ≤ x := Int.floor_le x
  have hhi : x < (q : ℝ) + 1 := Int.lt_floor_add_one x
  have hx' := abs_lt.mp hx
  change (↑(correctGeometricQuotient a b q) : ℝ) ≤ (a : ℝ) / b ∧
    (a : ℝ) / b < ↑(correctGeometricQuotient a b q) + 1
  unfold correctGeometricQuotient
  split_ifs with h₀ h₁
  · have hlt : (a : ℝ) < (q : ℝ) * b := by exact_mod_cast h₀
    have h := (div_lt_iff₀ hb').mpr hlt
    push_cast
    constructor <;> linarith
  · have hle : ((q : ℝ) + 1) * b ≤ (a : ℝ) := by exact_mod_cast h₁
    have h := (le_div_iff₀ hb').mpr hle
    push_cast
    constructor <;> linarith
  · have hle : (q : ℝ) * b ≤ (a : ℝ) := by exact_mod_cast le_of_not_gt h₀
    have hlt : (a : ℝ) < ((q : ℝ) + 1) * b := by exact_mod_cast lt_of_not_ge h₁
    exact ⟨(le_div_iff₀ hb').mpr hle, (div_lt_iff₀ hb').mpr hlt⟩

/-- Clearing the power-of-two denominator in the truncated geometric sum gives
an integer numerator using only powers, sums and products. -/
def geometricQuotientNumerator (a b : ℤ) (scale terms : ℕ) : ℤ :=
  let m := (2 : ℤ) ^ scale
  a * ∑ i ∈ range terms, (m - b) ^ i * m ^ (terms - 1 - i)

/-- The approximate quotient uses a dyadic floor, hence a signed right shift. -/
def geometricQuotient (a b : ℤ) (scale terms : ℕ) : ℤ :=
  let guess := Int.shiftRight (geometricQuotientNumerator a b scale terms) (scale * terms)
  correctGeometricQuotient a b guess

private theorem geometricQuotientNumerator_cast (a b : ℤ) (scale terms : ℕ) :
    let m := (2 : ℝ) ^ scale
    (geometricQuotientNumerator a b scale terms : ℝ) / m ^ terms =
      ((a : ℝ) / m) * ∑ i ∈ range terms, (1 - (b : ℝ) / m) ^ i := by
  let m := (2 : ℝ) ^ scale
  have hm : m ≠ 0 := by dsimp [m]; positivity
  change _ / m ^ terms = _
  simp only [geometricQuotientNumerator, Int.cast_mul, Int.cast_sum, Int.cast_pow, Int.cast_ofNat,
    Int.cast_sub]
  change (a : ℝ) * (∑ i ∈ range terms, (m - b) ^ i * m ^ (terms - 1 - i)) / m ^ terms = _
  simp only [Finset.mul_sum]
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hindex := Finset.mem_range.mp hi
  have ht : m ^ terms = m ^ i * m ^ (terms - 1 - i) * m := by
    rw [← pow_add, ← pow_succ]
    congr 1
    omega
  rw [show 1 - (b : ℝ) / m = (m - b) / m from by field_simp [hm], div_pow]
  rw [ht]
  field_simp [hm]
  dsimp [m]
  ring

private theorem geometricQuotientNumerator_error (a b : ℤ) (scale terms : ℕ)
    (hb : 0 < b) (hsmall : (2 : ℝ) ^ scale / 2 ≤ b) (hlarge : (b : ℝ) ≤ 2 ^ scale) :
    |(geometricQuotientNumerator a b scale terms : ℝ) / ((2 : ℝ) ^ scale) ^ terms -
      (a : ℝ) / b| ≤ |(a : ℝ)| * (1 / 2 : ℝ) ^ terms := by
  let m := (2 : ℝ) ^ scale
  let z := 1 - (b : ℝ) / m
  have hm : 0 < m := by dsimp [m]; positivity
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hz : 0 ≤ z := by
    dsimp [z]
    exact sub_nonneg.mpr ((div_le_one hm).mpr hlarge)
  have hz₁ : z ≤ 1 / 2 := by
    dsimp [z]
    have h := (le_div_iff₀ hm).mpr (show (1 / 2 : ℝ) * m ≤ b by linarith)
    linarith
  have he := geom_sum_mul_neg z terms
  have hh : 1 - z = (b : ℝ) / m := by dsimp [z]; ring
  rw [hh] at he
  have hsum : ((a : ℝ) / m) * (∑ i ∈ range terms, z ^ i) =
      (a : ℝ) / b * (1 - z ^ terms) := by
    rw [← he]
    field_simp [hm.ne', hb'.ne']
  change |(geometricQuotientNumerator a b scale terms : ℝ) / m ^ terms - (a : ℝ) / b| ≤ _
  rw [geometricQuotientNumerator_cast, ← show z = 1 - (b : ℝ) / m from rfl, hsum]
  have heq : (a : ℝ) / b * (1 - z ^ terms) - (a : ℝ) / b = -((a : ℝ) / b * z ^ terms) := by ring
  rw [heq, abs_neg, abs_mul, abs_div, abs_of_pos hb', abs_pow, abs_of_nonneg hz]
  have hb₁ : 1 ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
  exact mul_le_mul (div_le_self (abs_nonneg _) hb₁) (pow_le_pow_left₀ hz hz₁ _)
    (pow_nonneg hz _) (abs_nonneg _)

/-- With one more term than the dividend bit bound, the shift and adjacent
comparisons compute signed floor division exactly. -/
theorem geometricQuotient_eq (a b : ℤ) (scale width : ℕ)
    (hb : 0 < b) (hsmall : (2 : ℝ) ^ scale / 2 ≤ b) (hlarge : (b : ℝ) ≤ 2 ^ scale)
    (hwidth : |(a : ℝ)| ≤ (2 : ℝ) ^ width) :
    geometricQuotient a b scale (width + 1) = a / b := by
  let N := geometricQuotientNumerator a b scale (width + 1)
  let x := (N : ℝ) / (2 : ℝ) ^ (scale * (width + 1))
  have hx : |x - (a : ℝ) / b| < 1 := by
    dsimp [x, N]
    rw [pow_mul]
    refine (geometricQuotientNumerator_error a b scale (width + 1) hb hsmall hlarge).trans_lt ?_
    refine (mul_le_mul_of_nonneg_right hwidth (by positivity)).trans_lt ?_
    rw [pow_succ, ← mul_assoc, ← mul_pow]
    norm_num
  have hf : ⌊x⌋ = Int.shiftRight N (scale * (width + 1)) := by
    change ⌊x⌋ = N >>> (scale * (width + 1))
    rw [Int.shiftRight_eq_div_pow, Int.natCast_pow]
    change ⌊(N : ℝ) / (2 : ℝ) ^ (scale * (width + 1))⌋ =
      N / (2 : ℤ) ^ (scale * (width + 1))
    simpa only [Int.cast_pow, Int.cast_ofNat] using
      floor_intRatio N ((2 : ℤ) ^ (scale * (width + 1))) (by positivity)
  unfold geometricQuotient
  rw [← hf]
  exact correctGeometricQuotient_eq a b hb hx

end PolynomialSystems
