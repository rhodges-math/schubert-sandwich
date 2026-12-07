import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.FieldSimp

/-! # Indexed parity of a rounded signed dyadic -/

namespace Sandwich

private theorem testBit_half_succ (m : ℕ) :
    ((m + 1) / 2).testBit 0 = (m.testBit 1 ^^ m.testBit 0) := by
  simp only [Nat.testBit_eq_decide_div_mod_eq, pow_zero, pow_one, Nat.div_one]
  by_cases hhi : m / 2 % 2 = 1 <;> by_cases hlo : m % 2 = 1 <;>
    simp [hhi, hlo] <;> omega

/-- Rounding (N / 2^{q+1}) half up has parity given by two bits of (N). -/
theorem testBit_round_dyadic (N q : ℕ) :
    ((N + 2 ^ q) / 2 ^ (q + 1)).testBit 0 = (N.testBit (q + 1) ^^ N.testBit q) := by
  have heq : (N + 2 ^ q) / 2 ^ (q + 1) = (N / 2 ^ q + 1) / 2 := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul, Nat.add_div_right N (Nat.two_pow_pos q)]
  rw [heq]
  simpa only [Nat.testBit_div_two_pow, Nat.zero_add, Nat.add_comm 1 q] using
    testBit_half_succ (N / 2 ^ q)

/-- Exact rounding of a nonnegative dyadic uses a natural division. -/
theorem round_unsigned_dyadic (N q : ℕ) :
    round ((N : ℝ) / (2 : ℝ) ^ (q + 1)) = (((N + 2 ^ q) / 2 ^ (q + 1) : ℕ) : ℤ) := by
  rw [round_eq]
  have hfrac : (N : ℝ) / (2 : ℝ) ^ (q + 1) + 1 / 2 =
      ((N + 2 ^ q : ℕ) : ℝ) / ((2 ^ (q + 1) : ℕ) : ℝ) := by
    push_cast
    rw [pow_succ]
    field_simp
  rw [hfrac, Int.floor_div_natCast, Int.floor_natCast, Int.natCast_ediv]

/-- Away from ties, nearest-integer rounding commutes with changing the sign. -/
theorem round_neg_of_strict {x : ℝ} (hx : |x - (round x : ℝ)| < 1 / 2) :
    round (-x) = -round x := by
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hx
  apply round_eq_iff.mpr
  rw [Set.mem_Ico, Int.cast_neg]
  constructor <;> linarith

/-- Two magnitude bits give the rounded parity of a signed dyadic away from ties. -/
theorem round_signed_dyadic_bit (negative : Bool) (N q : ℕ)
    (h : let x := (N : ℝ) / (2 : ℝ) ^ (q + 1)
      let y := if negative then -x else x
      |y - (round y : ℝ)| < 1 / 2) :
    let x := (N : ℝ) / (2 : ℝ) ^ (q + 1)
    round (if negative then -x else x) % 2 = 1 ↔
      (N.testBit (q + 1) ^^ N.testBit q) = true := by
  let x := (N : ℝ) / (2 : ℝ) ^ (q + 1)
  change round (if negative then -x else x) % 2 = 1 ↔
    (N.testBit (q + 1) ^^ N.testBit q) = true
  have hs : round (if negative then -x else x) % 2 = round x % 2 := by
    cases negative
    · rfl
    have ht : |-x - (round (-x) : ℝ)| < 1 / 2 := h
    have hn := round_neg_of_strict ht
    rw [neg_neg] at hn
    change round (-x) % 2 = round x % 2
    omega
  rw [hs, show round x = _ from round_unsigned_dyadic N q, ← testBit_round_dyadic]
  simp only [Nat.testBit_eq_decide_div_mod_eq, pow_zero, Nat.div_one, decide_eq_true_eq]
  constructor <;> intro hparity <;> exact_mod_cast hparity

end Sandwich
