import SchubertSandwich.PolynomialSystems.DecoderEncoding.QELiteralAddress
import Complexitylib.Classes.P.NatCodes

/-! # Fixed-width binary fields in the elimination header -/

namespace PolynomialSystems

open Complexity

/-- The fixed binary fields agree with the bounded low-bit encoding. -/
theorem qeFixedBits_toBitsLE (width n : ℕ) :
    fixedNatBits width n = Nat.toBitsLE width n := by
  rw [qeFixedBits_eq, toBitsLE_eq_map_range]
  apply List.ext_getElem
  · simp
  · intro i _ _
    rw [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    exact Nat.testBit_eq_decide_div_mod_eq

end PolynomialSystems
