import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.SpecializedReadProduct
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Integer.SignCompression
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.PowerLayout
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.Subtract

/-! # Product of ternary query factors from stored sign and exponent bits -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- The two flags of a stored ternary sign are positive, then zero. -/
def recoverySignCode (s : SignType) (bit : Fin 2) : Bool :=
  if bit.val = 0 then decide (s = .pos) else decide (s = .zero)

/-- The two flags of a stored exponent are one, then two. -/
def recoveryExponentCode (e : Fin 3) (bit : Fin 2) : Bool :=
  if bit.val = 0 then decide (e = 1) else decide (e = 2)

/-- Select the Boolean gate in the circuit raising an encoded sign to a ternary power. -/
def recoveryPowerGate (layer wire : ℕ) : AddressedGate :=
  if layer = 0 then
    if wire = 0 then .disj 2 3
    else if wire = 1 then .neg 0
    else if wire = 2 then .copy 1
    else .copy 2
  else if layer = 1 then
    if wire = 0 then .conj 0 2 else .conj 1 3
  else if layer = 2 then
    if wire = 0 then .neg 0 else .neg 1
  else if wire = 0 then .copy 0 else .conj 0 1

/-- A nonzero exponent on zero makes the factor vanish. Only the first power can be negative. -/
abbrev recoveryPowerSchedule : LayerSchedule where
  literalCount := 4
  resultCount := 2
  width := 4
  depth := 4
  literalCount_le := le_rfl
  resultCount_le := by decide
  gate := recoveryPowerGate

/-- The sign power circuit returns the two-bit encoding of the sign raised to its given exponent. -/
theorem recoveryPowerSchedule_eval (s : SignType) (e : Fin 3) (bit : Fin 2) :
    recoveryPowerSchedule.circuit.eval (carryInputs (recoverySignCode s) (recoveryExponentCode
      e)) bit =
      sturmSignBit (s ^ e.val) bit := by
  cases s <;> fin_cases e <;> fin_cases bit <;> decide

/-- The fixed sign power circuit has a polynomial-time directory. -/
theorem recoveryPowerScheduleDirectory : LayerDirectory (fun _ => recoveryPowerSchedule) := by
  let c := DirectoryNat.constant
  refine ⟨c 4, c 2, c 4, c 4, ?_⟩
  intro shape layer wire _ hr hi
  let h0 := hi.eq (c 0)
  exact .branch (hr.eq (c 0))
    (.branch h0 (.disj (c 2) (c 3)) (.branch (hi.eq (c 1)) (.neg (c 0))
      (.branch (hi.eq (c 2)) (.copy (c 1)) (.copy (c 2)))))
    (.branch (hr.eq (c 1)) (.branch h0 (.conj (c 0) (c 2)) (.conj (c 1) (c 3)))
      (.branch (hr.eq (c 2)) (.branch h0 (.neg (c 0)) (.neg (c 1)))
        (.branch h0 (.copy (c 0)) (.conj (c 0) (c 1)))))

/-- Sign factors multiply as integers after decoding. -/
def recoverySignToInt : SignType →* ℤ where
  toFun := signedInteger
  map_one' := by decide
  map_mul' a b := by cases a <;> cases b <;> decide

/-- Converting the product of sign powers to an integer gives the product of the corresponding
integer powers. -/
theorem recoverySignToInt_prod {k : ℕ} (s : Fin (2 ^ k) → SignType) (e : Fin (2 ^ k) → Fin 3) :
    signedInteger (∏ j, s j ^ (e j).val) =
      ∏ j, (signedInteger (s j)) ^ (e j).val := by
  change recoverySignToInt (∏ j, s j ^ (e j).val) = _
  rw [map_prod]
  simp only [map_pow]
  rfl

/-- A signed word is nonzero in its low bit, and repeats negativity in its high bits. -/
theorem recoverySignWord_bit {q : ℕ} (s : SignType) (bit : Fin (2 ^ q)) :
    modularBit (signedInteger s : ZMod (2 ^ (2 ^ q))) bit =
      if bit.val = 0 then sturmSignBit s 0 else sturmSignBit s 0 && !(sturmSignBit s 1) := by
  cases s
  · simp [signedInteger, sturmSignBit, sturmOptionalSign, modularBit]
  · have h := modularBit_complement (0 : ZMod (2 ^ (2 ^ q))) bit
    change modularBit (-(0 : ZMod (2 ^ (2 ^ q))) - 1) bit = _ at h
    have hm : modularBit (-1 : ZMod (2 ^ (2 ^ q))) bit = true := by
      simpa only [neg_zero, zero_sub, modularBit, ZMod.val_zero, Nat.zero_testBit,
        Bool.not_false] using h
    simpa [signedInteger, sturmSignBit, sturmOptionalSign] using hm
  · simpa [signedInteger, sturmSignBit, sturmOptionalSign] using modularBit_one bit

end RelativizedClasses
