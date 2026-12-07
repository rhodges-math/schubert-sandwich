import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Signed.DivisionWords

/-! # Capacity for signed arithmetic words -/

namespace RelativizedClasses

/-- The signed representable interval of a word. -/
def signedWordFits (width : ℕ) (value : ℤ) : Prop :=
  -(2 : ℤ) ^ (width - 1) ≤ value ∧ value < (2 : ℤ) ^ (width - 1)

/-- An absolute bound smaller than the sign-bit scale implies signed fit. -/
theorem signedWordFits_of_abs_le {width bound : ℕ} {value : ℤ}
    (hwidth : bound + 1 < width) (hvalue : |value| ≤ (2 : ℤ) ^ bound) :
    signedWordFits width value := by
  have hp : (2 : ℤ) ^ bound < (2 : ℤ) ^ (width - 1) :=
    pow_lt_pow_right₀ (by decide) (by omega)
  have ha := abs_lt.mp (hvalue.trans_lt hp)
  exact ⟨ha.1.le, ha.2⟩

/-- The last bit reads the sign of a representable integer. -/
theorem modularBit_sign_width {width : ℕ} (hwidth : 0 < width) {value : ℤ}
    (hvalue : signedWordFits width value) :
    modularBit (value : ZMod (2 ^ width)) ⟨width - 1, by omega⟩ = decide (value < 0) := by
  cases width with
  | zero => omega
  | succ width =>
    exact modularBit_sign hvalue.1 hvalue.2

/-- Reading the shifted bit of a representable integer uses the saved sign above the top. -/
theorem modularBit_signedRightShift_width {width : ℕ} (hwidth : 0 < width) {value : ℤ}
    (hvalue : signedWordFits width value) (shift : ℕ) (i : Fin width) :
    modularBit ((value >>> shift : ℤ) : ZMod (2 ^ width)) i =
      modularBit (value : ZMod (2 ^ width)) ⟨min (shift + i.val) (width - 1), by omega⟩ := by
  cases width with
  | zero => omega
  | succ width =>
    exact modularBit_signedRightShift hvalue.1 hvalue.2 shift i

end RelativizedClasses
