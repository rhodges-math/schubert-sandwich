import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Leaf.ScheduleLayout

/-! # Exact local literals for the ternary Cramer circuit -/

namespace RelativizedClasses

open PolynomialSystems Matrix

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The integer character matrix of the three singleton signs and their three ternary powers. -/
abbrev recoveryLeafQueryMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  integerTernaryQueryMatrix recoveryLeafPower recoveryLeafPattern

private theorem recoveryLeafQueryMatrix_entry (i j : Fin 3) :
    recoveryLeafQueryMatrix i j = if i.val = 1 ∧ j.val = 0 then -1
      else if i.val = 0 ∨ j.val ≠ 1 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> decide

private theorem recoveryLeafMatrix_padded {q : ℕ} (h : 3 ≤ 2 ^ q)
    (i j : Fin (2 ^ q)) :
    PolynomialSystems.MatrixPadding.identityPad h recoveryLeafQueryMatrix i j =
      if i.val < 3 ∧ j.val < 3 then
        if i.val = 1 ∧ j.val = 0 then -1 else if i.val = 0 ∨ j.val ≠ 1 then 1 else 0
      else if i.val = j.val then 1 else 0 := by
  unfold PolynomialSystems.MatrixPadding.identityPad
  by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3
  · simpa only [hi, hj, dite_true, and_self, ite_true] using
      recoveryLeafQueryMatrix_entry ⟨i.val, hi⟩ ⟨j.val, hj⟩
  · have hn : i.val ≠ j.val := by omega
    simp only [hi, hj, hn, dite_true, dite_false, and_false, ite_false]
  · have hn : i.val ≠ j.val := by omega
    simp only [hi, hj, hn, dite_false, false_and, ite_true, ite_false]
  · simp only [hi, hj, dite_false, false_and, ite_false, Fin.ext_iff]

private theorem recoveryLeafBit_zero {q : ℕ} (i : Fin (2 ^ q)) :
    modularBit (0 : Word q) i = false := by simp [modularBit]

private theorem recoveryLeafBit_negOne {q : ℕ} (i : Fin (2 ^ q)) :
    modularBit (-1 : Word q) i = true := by
  have h := modularBit_complement (0 : Word q) i
  change modularBit (-(0 : Word q) - 1) i = !modularBit (0 : Word q) i at h
  simpa only [neg_zero, zero_sub, recoveryLeafBit_zero, Bool.not_false] using h

/-- When the matrix dimension fits, the leaf entry function agrees with the packed word for the
integer leaf query matrix. -/
theorem recoveryLeafMatrixBit_eq {q : ℕ} (h : 3 ≤ 2 ^ q) (wire : Fin (matrixBitWidth q)) :
    recoveryLeafMatrixBit q wire.val = matrixWordBits (integerMatrixWord h recoveryLeafQueryMatrix)
      wire := by
  let n := 2 ^ q
  have hn : 0 < n := Nat.two_pow_pos _
  let cell := wire.val / n
  have hc : cell < n * n := (Nat.div_lt_iff_lt_mul hn).mpr wire.isLt
  let i : Fin n := ⟨cell / n, (Nat.div_lt_iff_lt_mul hn).mpr hc⟩
  let j : Fin n := ⟨cell % n, Nat.mod_lt _ hn⟩
  let bit : Fin n := ⟨wire.val % n, Nat.mod_lt _ hn⟩
  change (if i.val < 3 ∧ j.val < 3 then
    if i.val = 1 ∧ j.val = 0 then true else decide ((i.val = 0 ∨ j.val ≠ 1) ∧ bit.val = 0)
    else decide (i.val = j.val ∧ bit.val = 0)) =
      modularBit ((PolynomialSystems.MatrixPadding.identityPad h recoveryLeafQueryMatrix i j
        : ℤ) : Word q) bit
  rw [recoveryLeafMatrix_padded]
  by_cases hi : i.val < 3 ∧ j.val < 3
  · rw [ite_eq_left hi, ite_eq_left hi]
    by_cases hneg : i.val = 1 ∧ j.val = 0
    · rw [ite_eq_left hneg, ite_eq_left hneg, Int.cast_neg, Int.cast_one, recoveryLeafBit_negOne]
    · rw [ite_eq_right hneg, ite_eq_right hneg]
      by_cases hp : i.val = 0 ∨ j.val ≠ 1
      · simp only [hp, ite_true, true_and, Int.cast_one, modularBit_one]
      · simp only [hp, ite_false, false_and, decide_false, Int.cast_zero, recoveryLeafBit_zero]
  · rw [ite_eq_right hi, ite_eq_right hi]
    by_cases hd : i.val = j.val
    · simp only [hd, true_and, ite_true, Int.cast_one, modularBit_one]
    · simp only [hd, false_and, decide_false, ite_false, Int.cast_zero, recoveryLeafBit_zero]

/-- The gather carries three bits per candidate column in its original signed order. -/
def recoveryLeafPayload {q : ℕ} (row : Fin (2 ^ q)) (bit : Fin 3) : Bool :=
  recoveryLeafCandidateBit row.val bit.val

/-- The leaf route supplies the fixed leaf matrix and padded moments to Cramer's rule, with the
three leaf payload records. -/
theorem recoveryLeafInputGate_eq {q m D leaf wordStart : ℕ}
    (h : 3 ≤ 2 ^ q) (read : ℕ → Bool) (b : Fin 3 → ℤ)
    (hb : ∀ (row : Fin 3) (bit : Fin (2 ^ q)),
      read (wordStart + (recoveryLeafKey m D leaf row.val * 2 ^ q + bit.val)) = modularBit
        (b row : Word q) bit) :
    (fun wire : Fin (recoveryLeafWorker q 0).literalCount =>
      (recoveryLeafInputGate q m D leaf wordStart wire.val).eval read) =
      flaggedPayloadInputs
        (signCramerInputs (integerMatrixWord h recoveryLeafQueryMatrix) (paddedSignMoments b))
        ((bitSource 3).packBlocks recoveryLeafPayload) := by
  funext wire
  let n := 2 ^ q
  let W := matrixBitWidth q
  let P := W + n * n
  have hwire : wire.val < P + n * 3 := wire.isLt
  by_cases hP : wire.val < P
  · rw [flaggedPayloadInputs, dite_eq_left hP]
    by_cases hW : wire.val < W
    · rw [recoveryLeafInputGate, ite_eq_left hW, AddressedGate.eval, signCramerInputs,
      dite_eq_left hW]
      exact recoveryLeafMatrixBit_eq h ⟨wire.val, hW⟩
    · let k : Fin (n * n) := ⟨wire.val - W, by omega⟩
      obtain ⟨row, bit, hk⟩ := exists_block_address k
      have hdiv : (wire.val - W) / n = row.val := by
        change k.val / n = row.val
        rw [hk, block_address_div row bit]
      have hmod : (wire.val - W) % n = bit.val := by
        change k.val % n = bit.val
        rw [hk, block_address_mod row bit]
      rw [recoveryLeafInputGate, ite_eq_right hW, ite_eq_left hP, hdiv, hmod, signCramerInputs,
        dite_eq_right hW]
      have he : (⟨wire.val - W, k.isLt⟩ : Fin (n * n)) =
          ⟨row.val * n + bit.val, block_address_lt row bit⟩ := Fin.ext hk
      rw [he, signMomentBits_at]
      by_cases hr : row.val < 3
      · rw [ite_eq_left hr, AddressedGate.eval, paddedSignMoments, dite_eq_left hr]
        exact hb ⟨row.val, hr⟩ bit
      · rw [ite_eq_right hr, AddressedGate.eval, paddedSignMoments, dite_eq_right hr,
        recoveryLeafBit_zero]
  · rw [flaggedPayloadInputs, dite_eq_right hP]
    let k : Fin (n * 3) := ⟨wire.val - P, by omega⟩
    have hW : ¬ wire.val < W := fun h => hP (h.trans_le (Nat.le_add_right _ _))
    change (recoveryLeafInputGate q m D leaf wordStart wire.val).eval read =
      (bitSource 3).packBlocks recoveryLeafPayload k
    rw [recoveryLeafInputGate, ite_eq_right hW, ite_eq_right hP, ite_eq_left k.isLt,
      AddressedGate.eval]
    obtain ⟨row, bit, hk⟩ := exists_block_address k
    change recoveryLeafCandidateBit (k.val / 3) (k.val % 3) = _
    simp only [LayerSchedule.packBlocks, hk, block_address_div row bit, block_address_mod row bit,
      show bit.val < (bitSource 3).literalCount from bit.isLt, dite_true, recoveryLeafPayload]

end RelativizedClasses
