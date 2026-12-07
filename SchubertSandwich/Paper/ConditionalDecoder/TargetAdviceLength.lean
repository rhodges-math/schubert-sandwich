import SchubertSandwich.Paper.ConditionalDecoder.TargetDecoderAdvice
import SchubertSandwich.Paper.ConditionalDecoder.RootParameterBounds

/-! # The hardwired advice and the free address are jointly polynomial in rank and log length -/

namespace Sandwich

open Complexity Encodings

local notation "d[" n "]" => (2 * (n * n))

private theorem size_add_le (x y : ℕ) : (x + y).size ≤ x.size + y.size + 1 := by
  have hx := (Nat.lt_size_self x).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.le_add_right x.size y.size))
  have hy := (Nat.lt_size_self y).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.le_add_left y.size x.size))
  apply Nat.size_le.mpr
  rw [pow_succ]
  omega

private theorem size_mul_le (x y : ℕ) : (x * y).size ≤ x.size + y.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self x) (Nat.lt_size_self y)

/-- Even for an exponentially long table the normal bins use short binary fields. -/
theorem targetBinWidth_size_le (d ell : ℕ) :
    targetBinWidth d (2 ^ ell) ≤ d + ell + 10 := by
  let L := (2 : ℕ) ^ ell
  have hL : L.size = ell + 1 := Nat.size_pow
  have h₁ := size_add_le L 2
  rw [hL, show (2 : ℕ).size = 2 by decide] at h₁
  have h₂ := size_mul_le (4 * d) (L + 2)
  have h₃ := size_mul_le 4 d
  have h₄ := size_add_le (4 * d * (L + 2)) 1
  have hsmall : d.size ≤ d := Nat.size_le.mpr Nat.lt_two_pow_self
  rw [show (4 : ℕ).size = 3 by decide] at h₃
  rw [Nat.size_one] at h₄
  change (4 * d * (L + 2) + 1).size ≤ _
  omega

end Sandwich
