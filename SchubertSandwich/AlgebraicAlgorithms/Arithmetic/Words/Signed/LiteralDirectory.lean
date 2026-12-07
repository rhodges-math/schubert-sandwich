import SchubertSandwich.AlgebraicAlgorithms.Algebra.Geometric.NumeratorFrames

/-! # Compact bit addresses for signed integer literals -/

namespace RelativizedClasses

open Complexity

/-- A negative literal's two's-complement word is the complement of its predecessor magnitude. -/
def signedLiteralBit (value : ℤ) (bit : ℕ) : Bool :=
  if value < 0 then !((value.natAbs - 1).testBit bit) else value.natAbs.testBit bit

/-- This gives the modular bit at every position, including when a word truncates the literal. -/
theorem modularBit_intCast_literal {width : ℕ} (value : ℤ) (bit : Fin width) :
    modularBit (value : ZMod (2 ^ width)) bit = signedLiteralBit value bit.val := by
  unfold signedLiteralBit
  by_cases h : value < 0
  · rw [ite_eq_left h]
    have hpos : 0 < value.natAbs := Int.natAbs_pos.mpr (ne_of_lt h)
    have hz : value = -(↑(value.natAbs - 1) : ℤ) - 1 := by
      have habs : (value.natAbs : ℤ) = -value := by rw [Int.natCast_natAbs, abs_of_neg h]
      have hsucc : value.natAbs - 1 + 1 = value.natAbs := by omega
      have hc := congrArg (fun n : ℕ => (n : ℤ)) hsucc
      simp only [Nat.cast_add, Nat.cast_one] at hc
      omega
    have he : (value : ZMod (2 ^ width)) = -(↑(value.natAbs - 1) : ZMod (2 ^ width)) - 1 := by
      have e := congrArg (fun x : ℤ => (x : ZMod (2 ^ width))) hz
      simpa only [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one] using e
    rw [he, modularBit_complement, modularBit_natCast]
  · rw [ite_eq_right h]
    have he : (value.natAbs : ℤ) = value := by
      rw [Int.natCast_natAbs, abs_of_nonneg (le_of_not_gt h)]
    have he' : (value.natAbs : ZMod (2 ^ width)) = (value : ZMod (2 ^ width)) := by
      simpa only [Int.cast_natCast] using congrArg (fun x : ℤ => (x : ZMod (2 ^ width))) he
    rw [← he', modularBit_natCast]

/-- A fixed signed constant can be emitted by one compact address test. -/
theorem signedLiteralDirectory {bit : List Bool → ℕ} (value : ℤ) (hb : DirectoryNat bit) :
    DirectoryGate (fun x => .constant (signedLiteralBit value (bit x))) := by
  by_cases h : value < 0
  · apply DirectoryGate.literal
    exact (((DirectoryNat.constant (value.natAbs - 1)).testBit hb).not.of_iff (fun x => by
      rw [signedLiteralBit, ite_eq_left h]
      cases (value.natAbs - 1).testBit (bit x) <;> decide))
  · apply DirectoryGate.literal
    exact (((DirectoryNat.constant value.natAbs).testBit hb).of_iff
      (fun x => by rw [signedLiteralBit, ite_eq_right h]))

end RelativizedClasses
