import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Binary.RegisterScan
import SchubertSandwich.LinearProgramming.Words.Add

/-! # Ripple addition and comparison as two-register scans -/

namespace RelativizedClasses

open Complexity LinearProgramming

/-- The carry is the state and the sum is the emitted digit. -/
def rippleAddressDigit (carry left right : Bool) : Bool × Bool :=
  (majB carry left right, sumB carry left right)

/-- A more significant differing digit supersedes the comparison of lower digits. -/
def compareAddressDigit (lower left right : Bool) : Bool × Bool :=
  let less := if left = right then lower else !left
  (less, less)

private theorem compareAddressDigit_value (lower left right : Bool) :
    (compareAddressDigit lower left right).1 =
      decide (left.toNat < right.toNat ∨ left = right ∧ lower = true) := by
  cases lower <;> cases left <;> cases right <;> rfl

/-- The last emitted comparison flag compares the decoded values, with the initial flag
settling the equality case. -/
theorem binaryZipScan_compare (lower : Bool) (left right : List Bool)
    (lengths : left.length = right.length) :
    (binaryZipScan compareAddressDigit lower left right).getLastD lower =
      decide (Nat.fromBitsLE left < Nat.fromBitsLE right ∨
        Nat.fromBitsLE left = Nat.fromBitsLE right ∧ lower = true) := by
  induction left generalizing right lower with
  | nil =>
    have empty : right = [] := List.length_eq_zero_iff.mp lengths.symm
    subst right
    cases lower <;> rfl
  | cons a as ih =>
    cases right with
    | nil => simp at lengths
    | cons b bs =>
      let state := (compareAddressDigit lower a b).1
      have same : as.length = bs.length := Nat.succ.inj lengths
      have lowerRight : (compareAddressDigit lower a b).2 = state := rfl
      have tail := ih state bs same
      have last :
          (binaryZipScan compareAddressDigit lower (a :: as) (b :: bs)).getLastD lower =
            (binaryZipScan compareAddressDigit state as bs).getLastD state := by
        rw [binaryZipScan]
        simp only [List.getElem?_cons_zero, Option.getD_some, List.drop_succ_cons, List.drop_zero,
          lowerRight]
        cases binaryZipScan compareAddressDigit state as bs <;> rfl
      rw [last, tail]
      apply Bool.eq_iff_iff.mpr
      simp only [Nat.fromBitsLE_cons, state, compareAddressDigit_value, decide_eq_true_eq]
      cases lower <;> cases a <;> cases b <;> simp <;> omega

end RelativizedClasses
