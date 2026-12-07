import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Carry.AdderPackedAddresses
import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.LinearAddressNormalization
import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.CompactArithmeticClock

/-! # Compact binary headers for arithmetic instruction stages -/

namespace RelativizedClasses

open Complexity LinearProgramming

private theorem add_toBitsLE (width left right : ℕ) :
    wadd (Nat.toBitsLE width left) (Nat.toBitsLE width right) =
      Nat.toBitsLE width (left + right) := by
  rw [← word_natCast, ← word_natCast, wadd_word, ← Nat.cast_add, word_natCast]

end RelativizedClasses
