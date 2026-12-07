import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.ModularWord
import Complexitylib.Classes.P.NatCodes

/-! # Bits of fixed-width shifted products -/

namespace RelativizedClasses

/-- A modular word viewed as a function on its bit addresses. -/
def modularBit {W : ℕ} (x : ZMod (2 ^ W)) (i : Fin W) : Bool := x.val.testBit i.val

/-- Tabulating all bit addresses agrees with the fixed-width list representation. -/
theorem modularWord_eq_ofFn (W : ℕ) (x : ZMod (2 ^ W)) :
    modularWord W x = List.ofFn (modularBit x) := by
  rw [modularWord, Complexity.toBitsLE_eq_map_range]
  apply List.ext_getElem
  · simp
  · intro i hl hr
    simp [modularBit, Nat.testBit_eq_decide_div_mod_eq]

/-- Left multiplication by a power of two shifts the addressed bit, truncating at the
word width. -/
theorem modularBit_shift {W : ℕ} (x : ZMod (2 ^ W)) (j : ℕ) (i : Fin W) :
    modularBit (x * 2 ^ j) i = (decide (j ≤ i.val) && x.val.testBit (i.val - j)) := by
  let : NeZero (2 ^ W : ℕ) := ⟨pow_ne_zero _ (by decide)⟩
  have h : (↑(x.val * 2 ^ j) : ZMod (2 ^ W)) = x * 2 ^ j := by
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_zmod_val]
  rw [← h, modularBit, ZMod.val_natCast, Nat.testBit_mod_two_pow, Nat.testBit_mul_two_pow]
  simp [i.isLt]

/-- One binary multiplier bit gates an entire shifted partial product. -/
theorem modularBit_shift_ite {W : ℕ} (x : ZMod (2 ^ W)) (bit : Bool) (j : ℕ) (i : Fin W) :
    modularBit (if bit then x * 2 ^ j else 0) i =
      (decide (j ≤ i.val) && (x.val.testBit (i.val - j) && bit)) := by
  cases bit
  · simp [modularBit]
  · simpa only [ite_eq_left rfl, ite_true, Bool.and_true] using modularBit_shift x j i

end RelativizedClasses
