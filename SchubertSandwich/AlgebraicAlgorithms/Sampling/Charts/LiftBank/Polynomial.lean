import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Radix.Convolution
import SchubertSandwich.PolynomialSystems.Elimination.FiniteLiftedSigns
import Mathlib.Algebra.Polynomial.Expand

/-! # Coefficients of the lift with the extra variable as the first radix digit -/

namespace PolynomialSystems

open Polynomial

/-- The unsigned lifted row as a univariate radix polynomial. -/
noncomputable def samplingLiftUnsigned (radix : ℕ) {m : ℕ} (p : Fin m → Polynomial ℤ) :
    Option (Fin 3 × Fin m) → Polynomial ℤ
  | none => X - 1
  | some (j, i) =>
    let P := expand ℤ radix (p i)
    if j.val = 0 then P
    else if j.val = 1 then X * P - 1 else X * P + 1

/-- The coefficient rule uses the lift digit and a possible constant correction. -/
def samplingLiftUnsignedCoeff (radix : ℕ) {m : ℕ} (p : Fin m → Polynomial ℤ) :
    Option (Fin 3 × Fin m) → ℕ → ℤ
  | none, k => if k = 0 then -1 else if k = 1 then 1 else 0
  | some (j, i), k =>
    if j.val = 0 then
      if k % radix = 0 then (p i).coeff (k / radix) else 0
    else if k % radix = 1 then (p i).coeff (k / radix)
    else if k = 0 then if j.val = 1 then -1 else 1
    else 0

/-- Applying the row sign negates every coefficient word. An absent row is zero. -/
noncomputable def samplingLiftPolynomial (radix : ℕ) {m : ℕ} (p : Fin m → Polynomial ℤ) :
    Option (LiftedSignTest (Fin m)) → Polynomial ℤ
  | none => 0
  | some (test, sign) =>
    let P := samplingLiftUnsigned radix p test
    if sign then -P else P

private theorem mod_succ_eq_one {radix : ℕ} (hr : 1 < radix) (k : ℕ) :
    (k + 1) % radix = 1 ↔ k % radix = 0 := by
  have hn := Nat.mod_lt k (by omega : 0 < radix)
  rw [Nat.add_mod, Nat.mod_eq_of_lt hr]
  by_cases h : k % radix + 1 < radix
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [show k % radix + 1 = radix by omega, Nat.mod_self]
    omega

private theorem coeff_X_expand {radix : ℕ} (hr : 1 < radix) (p : Polynomial ℤ) (k : ℕ) :
    (X * expand ℤ radix p).coeff k = if k % radix = 1 then p.coeff (k / radix) else 0 := by
  have hR : 0 < radix := by omega
  cases k with
  | zero => simp
  | succ k =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_expand hR]
    simp only [Nat.dvd_iff_mod_eq_zero, mod_succ_eq_one hr]
    by_cases hk : k % radix = 0
    · rw [ite_eq_left hk, ite_eq_left hk]
      have hd : radix ∣ k := Nat.dvd_iff_mod_eq_zero.mpr hk
      obtain ⟨b, rfl⟩ := hd
      rw [Nat.mul_div_cancel_left _ hR, Nat.mul_add_div hR, Nat.div_eq_of_lt hr, Nat.add_zero]
    · rw [ite_eq_right hk, ite_eq_right hk]

/-- The raw bank's arithmetic rule gives the coefficient of the lifted polynomial. -/
theorem coeff_samplingLiftUnsigned {radix m : ℕ} (hr : 1 < radix) (p : Fin m → Polynomial ℤ)
    (test : Option (Fin 3 × Fin m)) (k : ℕ) :
    (samplingLiftUnsigned radix p test).coeff k = samplingLiftUnsignedCoeff radix p test k := by
  cases test with
  | none =>
    simp only [samplingLiftUnsigned, samplingLiftUnsignedCoeff, Polynomial.coeff_sub,
      Polynomial.coeff_X, Polynomial.coeff_one]
    split_ifs <;> omega
  | some t =>
    obtain ⟨j, i⟩ := t
    dsimp only [samplingLiftUnsigned, samplingLiftUnsignedCoeff]
    by_cases hj : j.val = 0
    · rw [ite_eq_left hj, ite_eq_left hj, Polynomial.coeff_expand (by omega : 0 < radix)]
      simp only [Nat.dvd_iff_mod_eq_zero]
    · rw [ite_eq_right hj, ite_eq_right hj]
      have hzero : k = 0 → ¬ k % radix = 1 := by
        rintro rfl
        simp
      by_cases h₁ : j.val = 1
      · rw [ite_eq_left h₁, Polynomial.coeff_sub, Polynomial.coeff_one, coeff_X_expand hr]
        split_ifs <;> omega
      · rw [ite_eq_right h₁, Polynomial.coeff_add, Polynomial.coeff_one, coeff_X_expand hr]
        split_ifs <;> omega

end PolynomialSystems
