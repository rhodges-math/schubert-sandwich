import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.SpecializedReadProduct
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.SpecializedReadPrefixTerms
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Readout.SpecializedReadSelect

/-! # Address the parity and local factors of every endpoint product -/

namespace RelativizedClasses

/-- The negative endpoint occupies the first bank of products. -/
def sturmPrefixTermRoute (q : ℕ) (initial parity factors : ℕ → ℕ) (wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  let width := (sturmSignReduction (q + 1)).width
  let block := wire / width
  let row := block % n
  let term := wire % width / 4
  let bit := wire % width % 4
  if 2 ≤ bit then .constant true
  else if term = 0 then
    if bit = 0 ∨ n ≤ block then .constant true else .neg (parity row)
  else if term = 1 then .copy (initial (2 * (row % 2) + bit))
  else if term - 2 < row / 2 then .copy (factors (2 * (2 * (term - 2) + row % 2) + bit))
  else .constant true

private theorem sturmIdentitySignBit (b : Fin 2) : sturmSignBit 1 b = true := by
  fin_cases b <;> decide

/-- Each factor record contains its two sign bits followed by two true padding bits. -/
theorem sturmSignReductionInputs_at {q : ℕ} (values : ℕ → SignType) (term : Fin (2 ^ q))
    (bit : Fin 4) :
    sturmSignReductionInputs values ⟨term.val * 4 + bit.val, block_address_lt term bit⟩ =
      if h : bit.val < 2 then sturmSignBit (values term.val) ⟨bit.val, h⟩ else true := by
  simp only [sturmSignReductionInputs, encodedProductInputs, LayerSchedule.packBlocks,
    block_address_div term bit, block_address_mod term bit,
    dite_eq_left bit.isLt, binaryBitInputs, Fin.val_cast, carryInputs]
  by_cases h : bit.val < 2
  · rw [dite_eq_left h, dite_eq_left h]
  · rw [dite_eq_right h, dite_eq_right h, sturmIdentitySignBit]

private theorem sturmParitySignBit_zero (negative : Bool) (degree : ℕ) :
    sturmSignBit (sturmParitySign negative degree) 0 = true := by
  unfold sturmParitySign
  split <;> decide

private theorem sturmParitySignBit_one (negative : Bool) (degree : ℕ) :
    sturmSignBit (sturmParitySign negative degree) 1 = !(negative && decide (degree % 2 = 1)) := by
  unfold sturmParitySign
  cases negative <;> by_cases h : degree % 2 = 1 <;> simp [sturmSignBit, sturmOptionalSign, h]

/-- A routed endpoint term reads the appropriate leading sign, local factor, or degree parity. -/
theorem sturmPrefixTermRoute_at {q : ℕ} (initial parity factors : ℕ → ℕ) (read : ℕ → Bool)
    (degrees : List ℕ) (left right : SignType) (factor : ℕ → SignType)
    (block : Fin (2 * 2 ^ q)) (t : Fin (2 ^ (q + 1))) (bit : Fin 4)
    (hLead : ∀ b : Fin 2, read (initial b.val) = sturmSignBit left b)
    (hRight : ∀ b : Fin 2, read (initial (2 + b.val)) = sturmSignBit right b)
    (hParity : ∀ j : Fin (2 ^ q), read (parity j.val) = decide ((degrees.getD j.val 0) % 2 = 1))
    (hFactor : ∀ j : Fin (2 ^ q), ∀ b : Fin 2, read (factors (2 * j.val + b.val)) =
      sturmSignBit (factor j.val) b) :
    let W := (sturmSignReduction (q + 1)).width
    let row : Fin (2 ^ q) := ⟨block.val % 2 ^ q, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    let negative := decide (block.val < 2 ^ q)
    (sturmPrefixTermRoute q initial parity factors (block.val * W + (t.val * 4 + bit.val))).eval
      read =
      sturmSignReductionInputs (sturmPrefixTerm degrees left right factor negative row.val)
        ⟨t.val * 4 + bit.val, block_address_lt t bit⟩ := by
  intro W row negative
  let k : Fin W := ⟨t.val * 4 + bit.val, block_address_lt t bit⟩
  rw [sturmSignReductionInputs_at]
  have hd : (block.val * W + (t.val * 4 + bit.val)) / (2 ^ (q + 1) * 4) = block.val :=
    block_address_div block k
  have hm : (block.val * W + (t.val * 4 + bit.val)) % (2 ^ (q + 1) * 4) = t.val * 4 + bit.val :=
    block_address_mod block k
  unfold sturmPrefixTermRoute
  dsimp only
  rw [hd, hm, block_address_div t bit, block_address_mod t bit]
  change (if 2 ≤ bit.val then AddressedGate.constant true
    else if t.val = 0 then if bit.val = 0 ∨ 2 ^ q ≤ block.val then .constant true else .neg
      (parity row.val)
    else if t.val = 1 then .copy (initial (2 * (row.val % 2) + bit.val))
    else if t.val - 2 < row.val / 2 then .copy (factors (2 * (2 * (t.val - 2) + row.val %
      2) + bit.val))
    else .constant true).eval read = _
  by_cases hb : bit.val < 2
  · rw [ite_eq_right (Nat.not_le_of_lt hb), dite_eq_left hb]
    let b : Fin 2 := ⟨bit.val, hb⟩
    by_cases ht : t.val = 0
    · rw [ite_eq_left ht, sturmPrefixTerm, ite_eq_left ht]
      by_cases h0 : bit.val = 0
      · simp only [h0, true_or, ite_true, AddressedGate.eval]
        exact (sturmParitySignBit_zero _ _).symm
      · have h1 : bit.val = 1 := by omega
        have hEq : b = 1 := Fin.ext h1
        rw [show (⟨bit.val, hb⟩ : Fin 2) = 1 from hEq, sturmParitySignBit_one]
        by_cases hNeg : block.val < 2 ^ q
        · rw [ite_eq_right (not_or.mpr ⟨h0, Nat.not_le_of_lt hNeg⟩), AddressedGate.eval,
          hParity row]
          simp only [negative, decide_eq_true hNeg, Bool.true_and]
        · rw [ite_eq_left (Or.inr (Nat.le_of_not_gt hNeg)), AddressedGate.eval]
          simp only [negative, decide_eq_false hNeg, Bool.false_and, Bool.not_false]
    · rw [ite_eq_right ht, sturmPrefixTerm, ite_eq_right ht]
      by_cases hSecond : t.val = 1
      · rw [ite_eq_left hSecond, ite_eq_left hSecond, AddressedGate.eval]
        by_cases hEven : row.val % 2 = 0
        · rw [ite_eq_left hEven, hEven, Nat.mul_zero, Nat.zero_add]
          exact hLead b
        · have hOdd : row.val % 2 = 1 := by omega
          rw [ite_eq_right hEven, hOdd, Nat.mul_one]
          exact hRight b
      · rw [ite_eq_right hSecond, ite_eq_right hSecond]
        by_cases hc : t.val - 2 < row.val / 2
        · rw [ite_eq_left hc, ite_eq_left hc, AddressedGate.eval]
          let j : Fin (2 ^ q) := ⟨2 * (t.val - 2) + row.val % 2, by
            have hRow := row.isLt
            have hDiv := Nat.mod_add_div row.val 2
            omega⟩
          exact hFactor j b
        · rw [ite_eq_right hc, ite_eq_right hc, AddressedGate.eval, sturmIdentitySignBit]
  · rw [ite_eq_left (Nat.le_of_not_gt hb), dite_eq_right hb, AddressedGate.eval]

end RelativizedClasses
