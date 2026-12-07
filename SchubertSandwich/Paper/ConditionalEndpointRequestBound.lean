import SchubertSandwich.Paper.DyadicBitRequest
import Mathlib.Data.Nat.Size

/-! # Rejecting an overlong dyadic position with bounded workspace -/

namespace Sandwich

/-- The request can only have a nonzero answer if its part of the input fits this many cells.
The binary point of the approximant is `precision + 2` places from its units digit. -/
def endpointRequestLength (precision magnitudeBits : ℕ) : ℕ :=
    (precision + 2 + magnitudeBits).size + 2

private theorem requestCode_length (position : ℤ) :
    (DyadicBitRequest.digit position).code.length = position.natAbs.size + 2 := by
  simp only [DyadicBitRequest.code, List.length_cons, Nat.size_eq_bits_len]

/-- A request for a nonnegative digit through the working precision fits the small header budget. -/
theorem endpointRequestLength_of_nonnegative {j : ℤ} {precision : ℕ}
    (positive : 0 ≤ j) (within : j ≤ precision) (magnitude : ℕ) :
    (DyadicBitRequest.digit j).code.length ≤ endpointRequestLength precision magnitude := by
  have h : j.natAbs ≤ precision + 2 + magnitude := by omega
  rw [requestCode_length, endpointRequestLength]
  exact Nat.add_le_add_right (Nat.size_le_size h) 2

/-- The machine can return zero as soon as a canonical request exceeds its allotted length,
without loading the entire integer onto a work tape. -/
theorem endpointRequest_read_of_long (z : ℤ) {precision magnitudeBits : ℕ}
    (fits : z.natAbs < 2 ^ magnitudeBits) (request : DyadicBitRequest)
    (long : endpointRequestLength precision magnitudeBits < request.code.length) :
    request.read z (precision + 2) = false := by
  cases request with
  | sign => simp [endpointRequestLength, DyadicBitRequest.code] at long
  | digit j =>
    have h := requestCode_length j
    have large : precision + 2 + magnitudeBits < j.natAbs := by
      by_contra! small
      have hs := Nat.size_le_size small
      unfold endpointRequestLength at long
      omega
    change (if 0 ≤ ((precision + 2 : ℕ) : ℤ) - j then
      z.natAbs.testBit (((precision + 2 : ℕ) : ℤ) - j).toNat else false) = false
    by_cases hsign : j < 0
    · have hAbs : (j.natAbs : ℤ) = -j := by omega
      have hdiff : 0 ≤ ((precision + 2 : ℕ) : ℤ) - j := by omega
      rw [ite_eq_left hdiff]
      have place : magnitudeBits ≤ (((precision + 2 : ℕ) : ℤ) - j).toNat := by omega
      exact Nat.testBit_eq_false_of_lt (fits.trans_le (Nat.pow_le_pow_right (by decide) place))
    · have hAbs : (j.natAbs : ℤ) = j := by omega
      rw [ite_eq_right (by omega)]

end Sandwich
