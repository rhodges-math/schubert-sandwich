import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.DensePolynomialSumBank
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.DensePolyProductBank
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Polynomials.TruncatedPolynomialPower

/-! # Packing polynomial prefixes into padded binary-operation blocks -/

namespace RelativizedClasses

open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- A polynomial occupies the low prefix of each block. All remaining
literal and padding positions are zero. -/
theorem polynomialPrefixBlock_bit {q n : ℕ} (S : LayerSchedule)
    (hS : S.literalCount = 2 * (2 ^ q * 2 ^ q)) (p : ℕ → (Word q)[X])
    (row : Fin n) (bit : Fin S.width) :
    S.packBlocks (fun j : Fin n => fun i => carryInputs (polynomialPrefixBits (p j.val))
      (polynomialPrefixBits 0) (i.cast hS)) ⟨row.val * S.width + bit.val, block_address_lt
        row bit⟩ =
      if h : bit.val < 2 ^ q * 2 ^ q then polynomialPrefixBits (p row.val) ⟨bit.val,
        h⟩ else false := by
  simp only [LayerSchedule.packBlocks, block_address_div row bit, block_address_mod row bit]
  by_cases hi : bit.val < S.literalCount
  · rw [dite_eq_left hi]
    simp only [carryInputs, Fin.val_cast]
    by_cases hb : bit.val < 2 ^ q * 2 ^ q
    · rw [dite_eq_left hb, dite_eq_left hb]
    · rw [dite_eq_right hb, dite_eq_right hb, polynomialPrefixBits_zero]
  · have hNo : ¬ bit.val < 2 ^ q * 2 ^ q := fun h =>
      hi (h.trans_le (hS.symm ▸ Nat.le_mul_of_pos_left _ (by decide)))
    rw [dite_eq_right hi, dite_eq_right hNo]

end RelativizedClasses
