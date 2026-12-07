import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.ParallelDivision
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Signed.WordCapacity

/-! # Signed decoding of an exactly represented divider output -/

namespace RelativizedClasses

/-- Decode the signed integer in a nonempty two's-complement word. -/
def signedWordValue {width : ℕ} (word : ZMod (2 ^ width)) : ℤ :=
  if (2 : ℤ) ^ (width - 1) ≤ (word.val : ℤ) then (word.val : ℤ) - (2 : ℤ) ^ width
  else (word.val : ℤ)

/-- Reading a fitting signed word recovers the represented integer. -/
theorem signedWordValue_intCast {width : ℕ} (positive : 0 < width) {value : ℤ}
    (fits : signedWordFits width value) :
    signedWordValue (value : ZMod (2 ^ width)) = value := by
  let _ : NeZero (2 ^ width : ℕ) := ⟨pow_ne_zero _ (by decide)⟩
  let cutoff : ℤ := 2 ^ (width - 1)
  let modulus : ℤ := 2 ^ width
  have cutoffPos : 0 < cutoff := by positivity
  have modulusEq : modulus = 2 * cutoff := by
    change (2 : ℤ) ^ width = _
    conv_lhs => rw [show width = (width - 1) + 1 by omega]
    rw [pow_succ']
  have cod : ((value : ZMod (2 ^ width)).val : ℤ) = value % modulus := by
    rw [ZMod.val_intCast, Int.natCast_pow]
    rfl
  have lower : -cutoff ≤ value := fits.1
  have upper : value < cutoff := fits.2
  unfold signedWordValue
  rw [cod]
  change (if cutoff ≤ value % modulus then value % modulus - modulus else value % modulus) = value
  by_cases nonneg : 0 ≤ value
  · rw [Int.emod_eq_of_lt nonneg (by omega), ite_eq_right (not_le.mpr upper)]
  · have addRange : 0 ≤ value + modulus ∧ value + modulus < modulus := by omega
    have residue : value % modulus = value + modulus := by
      calc
        value % modulus = (value + modulus) % modulus := by
          rw [Int.add_emod, Int.emod_self, add_zero, Int.emod_emod]
        _ = value + modulus := Int.emod_eq_of_lt addRange.1 addRange.2
    rw [residue, ite_eq_left (by omega)]
    omega

end RelativizedClasses
