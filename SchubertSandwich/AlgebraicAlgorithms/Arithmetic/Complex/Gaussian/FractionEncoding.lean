import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Rational.TaylorPanel
import Mathlib.Data.Rat.Floor

/-! # Integer words with a shared denominator for Gaussian rational arithmetic -/

namespace PolynomialSystems

/-- Both coordinates use the same positive denominator. -/
structure GaussianFraction where
  /-- The real numerator. -/
  real : ℤ
  /-- The imaginary numerator. -/
  imag : ℤ
  /-- The common denominator. -/
  denominator : ℕ
  /-- Denominators are nonzero. -/
  denominator_pos : 0 < denominator

namespace GaussianFraction

/-- Interpret the integer words as a rational pair. -/
def value (x : GaussianFraction) : GaussianRational :=
  ⟨(x.real : ℚ) / x.denominator, (x.imag : ℚ) / x.denominator⟩

/-- Use denominator one for integral coefficients. -/
def ofInt (a b : ℤ) : GaussianFraction := ⟨a, b, 1, Nat.one_pos⟩

/-- A pair of integer components represents the Gaussian rational with those components. -/
@[simp] theorem value_ofInt (a b : ℤ) :
    (ofInt a b).value = (⟨(a : ℚ), (b : ℚ)⟩ : GaussianRational) := by
  apply QuadraticAlgebra.ext <;> simp [value, ofInt]

/-- Add after scaling each numerator by the other denominator. -/
def add (x y : GaussianFraction) : GaussianFraction :=
  ⟨x.real * y.denominator + y.real * x.denominator,
    x.imag * y.denominator + y.imag * x.denominator,
    x.denominator * y.denominator, Nat.mul_pos x.denominator_pos y.denominator_pos⟩

/-- Subtract by negating both numerator words. -/
def neg (x : GaussianFraction) : GaussianFraction :=
  ⟨-x.real, -x.imag, x.denominator, x.denominator_pos⟩

/-- Multiply Gaussian integer numerators and the positive denominators. -/
def mul (x y : GaussianFraction) : GaussianFraction :=
  ⟨x.real * y.real - x.imag * y.imag, x.real * y.imag + x.imag * y.real,
    x.denominator * y.denominator, Nat.mul_pos x.denominator_pos y.denominator_pos⟩

private theorem denominator_ne_zero (x : GaussianFraction) : (x.denominator : ℚ) ≠ 0 := by
  exact_mod_cast x.denominator_pos.ne'

/-- Adding fraction representations adds their Gaussian rational values. -/
@[simp] theorem value_add (x y : GaussianFraction) : (add x y).value = x.value + y.value := by
  apply QuadraticAlgebra.ext <;>
    simp [value, add] <;> field_simp [x.denominator_ne_zero, y.denominator_ne_zero]

/-- Negating a fraction representation negates its Gaussian rational value. -/
@[simp] theorem value_neg (x : GaussianFraction) : (neg x).value = -x.value := by
  apply QuadraticAlgebra.ext <;> simp [value, neg, neg_div]

/-- Multiplying fraction representations multiplies their Gaussian rational values. -/
@[simp] theorem value_mul (x y : GaussianFraction) : (mul x y).value = x.value * y.value := by
  apply QuadraticAlgebra.ext <;>
    simp [value, mul, sub_eq_add_neg] <;> field_simp [x.denominator_ne_zero, y.denominator_ne_zero]

/-- The squared norm of a pair of integer numerators. -/
def squaredNumeratorNorm (x : GaussianFraction) : ℕ :=
  x.real.natAbs ^ 2 + x.imag.natAbs ^ 2

private theorem cast_squaredNumeratorNorm (x : GaussianFraction) :
    (x.squaredNumeratorNorm : ℚ) = (x.real : ℚ) ^ 2 + (x.imag : ℚ) ^ 2 := by
  have h (z : ℤ) : (z.natAbs : ℚ) ^ 2 = (z : ℚ) ^ 2 := by
    have he : ((z.natAbs ^ 2 : ℕ) : ℤ) = z ^ 2 := by
      simpa only [pow_two] using (Int.natAbs_mul_self (a := z))
    simpa only [Int.cast_natCast, Int.cast_pow, Nat.cast_pow] using congrArg (fun t : ℤ =>
      (t : ℚ)) he
  push_cast [squaredNumeratorNorm]
  rw [h, h]

/-- The reciprocal uses the conjugate numerators and their squared norm. -/
def inv (x : GaussianFraction) : GaussianFraction :=
  if h : 0 < x.squaredNumeratorNorm then
    ⟨x.real * x.denominator, -x.imag * x.denominator, x.squaredNumeratorNorm, h⟩
  else ofInt 0 0

/-- Inverting the fraction representation inverts its Gaussian rational value. -/
@[simp] theorem value_inv (x : GaussianFraction) : x.inv.value = x.value⁻¹ := by
  unfold inv
  split
  next h =>
    have hn : (x.squaredNumeratorNorm : ℚ) ≠ 0 := by exact_mod_cast h.ne'
    apply eq_inv_of_mul_eq_one_right
    apply QuadraticAlgebra.ext
    · change _ = (1 : ℚ)
      simp [value]
      field_simp [x.denominator_ne_zero, hn]
      rw [cast_squaredNumeratorNorm]
    · change _ = (0 : ℚ)
      simp [value]
      field_simp [x.denominator_ne_zero, hn]
      ring
  next h =>
    have hz : x.squaredNumeratorNorm = 0 := Nat.eq_zero_of_not_pos h
    have hre : x.real = 0 := by
      unfold squaredNumeratorNorm at hz
      exact Int.natAbs_eq_zero.mp ((Nat.pow_eq_zero.mp (Nat.add_eq_zero_iff.mp hz).1).1)
    have him : x.imag = 0 := by
      unfold squaredNumeratorNorm at hz
      exact Int.natAbs_eq_zero.mp ((Nat.pow_eq_zero.mp (Nat.add_eq_zero_iff.mp hz).2).1)
    have hv : x.value = 0 := by apply QuadraticAlgebra.ext <;> simp [value, hre, him]
    rw [hv, inv_zero, value_ofInt]
    rfl

/-- Test the component widths needed for the fixed modular circuits. -/
def Fits (x : GaussianFraction) (width : ℕ) : Prop :=
  x.real.natAbs + x.imag.natAbs ≤ 2 ^ width ∧ x.denominator ≤ 2 ^ width

/-- Increasing the bound keeps both numerator and denominator words within range. -/
theorem fits_mono {x : GaussianFraction} {u v : ℕ}
    (hu : x.Fits u) (hle : u ≤ v) :
    x.Fits v := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) hle
  exact ⟨hu.1.trans h, hu.2.trans h⟩

/-- Products add the width bounds when measured in the absolute sum of coordinates. -/
theorem fits_mul {x y : GaussianFraction} {u v : ℕ} (hx : x.Fits u) (hy : y.Fits v) :
    (mul x y).Fits (u + v) := by
  rw [Fits, pow_add]
  constructor
  · calc
      _ ≤ (x.real.natAbs * y.real.natAbs + x.imag.natAbs * y.imag.natAbs) +
            (x.real.natAbs * y.imag.natAbs + x.imag.natAbs * y.real.natAbs) := by
        simp only [mul]
        exact Nat.add_le_add (by simpa only [Int.natAbs_mul] using
          (Int.natAbs_sub_le (x.real * y.real) (x.imag * y.imag)))
          (by simpa only [Int.natAbs_mul] using (Int.natAbs_add_le (x.real * y.imag)
            (x.imag * y.real)))
      _ = (x.real.natAbs + x.imag.natAbs) * (y.real.natAbs + y.imag.natAbs) := by ring
      _ ≤ _ := Nat.mul_le_mul hx.1 hy.1
  · exact Nat.mul_le_mul hx.2 hy.2

/-- Addition needs just one extra bit beyond the two input widths. -/
theorem fits_add {x y : GaussianFraction} {u v : ℕ} (hx : x.Fits u) (hy : y.Fits v) :
    (add x y).Fits (u + v + 1) := by
  have hb : 2 ^ (u + v + 1) = 2 ^ u * 2 ^ v + 2 ^ u * 2 ^ v := by
    rw [pow_succ, pow_add, Nat.mul_two]
  rw [Fits, hb]
  constructor
  · calc
      _ ≤ (x.real.natAbs * y.denominator + y.real.natAbs * x.denominator) +
            (x.imag.natAbs * y.denominator + y.imag.natAbs * x.denominator) := by
        simp only [add]
        exact Nat.add_le_add (by simpa only [Int.natAbs_mul, Int.natAbs_natCast] using
          (Int.natAbs_add_le (x.real * y.denominator) (y.real * x.denominator)))
          (by simpa only [Int.natAbs_mul, Int.natAbs_natCast] using
            (Int.natAbs_add_le (x.imag * y.denominator) (y.imag * x.denominator)))
      _ = (x.real.natAbs + x.imag.natAbs) * y.denominator +
            x.denominator * (y.real.natAbs + y.imag.natAbs) := by ring
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul hx.1 hy.2) (Nat.mul_le_mul hx.2 hy.1)
  · exact (Nat.mul_le_mul hx.2 hy.2).trans (Nat.le_add_right _ _)

/-- A reciprocal fits twice the input width. -/
theorem fits_inv {x : GaussianFraction} {width : ℕ} (hx : x.Fits width) :
    x.inv.Fits (width + width) := by
  unfold inv
  split
  next _ =>
    rw [Fits, pow_add]
    constructor
    · simp only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_neg]
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul hx.1 hx.2
    · calc
        x.squaredNumeratorNorm ≤ (x.real.natAbs + x.imag.natAbs) ^ 2 := by
          unfold squaredNumeratorNorm
          rw [add_sq]
          omega
        _ ≤ _ := by simp only [pow_two]; exact Nat.mul_le_mul hx.1 hx.1
  next _ =>
    exact ⟨by simp [ofInt], Nat.succ_le_of_lt (Nat.two_pow_pos _)⟩

/-- Floor rounding a rational coordinate is signed integer division. -/
theorem floor_scaled (z : ℤ) (denominator precision : ℕ) :
    (⌊(2 : ℚ) ^ precision * ((z : ℚ) / denominator)⌋ : ℤ) =
      ((2 : ℤ) ^ precision * z) / (denominator : ℤ) := by
  rw [← mul_div_assoc, ← Int.cast_ofNat (R := ℚ) (n := 2), ← Int.cast_pow, ← Int.cast_mul,
    Rat.floor_intCast_div_natCast]

end GaussianFraction

end PolynomialSystems
