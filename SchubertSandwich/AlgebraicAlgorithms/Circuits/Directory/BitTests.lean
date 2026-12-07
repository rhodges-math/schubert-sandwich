import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.NatDivision

/-! # Test a bit of a compact address without expanding a long shift -/

namespace RelativizedClasses.DirectoryNat

open Complexity

/-- If a place is outside the written numeral, the corresponding bit is zero. -/
theorem testBit {n i : List Bool → ℕ} (hn : DirectoryNat n) (hi : DirectoryNat i) :
    FPPred (fun x => (n x).testBit (i x) = true) := by
  let j := fun x => Nat.min (i x) (n x).size
  have hj : UnaryFn j :=
    (UnaryFn.fromBitsLE_min hi hn.size_unary).of_eq (fun x => by simp only [j, Nat.fromBitsLE_bits])
  let scale := DirectoryNat.twoPow hj
  let digit := (hn.div scale).mod (DirectoryNat.constant 2)
  refine (digit.eq (DirectoryNat.constant 1)).of_iff fun x => ?_
  by_cases h : i x ≤ (n x).size
  · have equal : j x = i x := Nat.min_eq_left h
    rw [equal, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  · have equal : j x = (n x).size := Nat.min_eq_right (le_of_not_ge h)
    rw [equal]
    have hsmall : n x < 2 ^ (n x).size := Nat.size_le.mp le_rfl
    have large : n x < 2 ^ (i x) := hsmall.trans_le (Nat.pow_le_pow_right (by decide)
      (le_of_not_ge h))
    rw [Nat.div_eq_of_lt hsmall, Nat.zero_mod, Nat.testBit_lt_two_pow large]
    decide

end RelativizedClasses.DirectoryNat
