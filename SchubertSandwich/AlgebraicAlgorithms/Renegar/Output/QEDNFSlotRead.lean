import SchubertSandwich.AlgebraicAlgorithms.Renegar.Output.QEDNFSchedule
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Output.Fields

/-! # Verify the output gate for one atom record -/

namespace RelativizedClasses

open PolynomialSystems

private theorem signedBit_zero (bit : ℕ) : signedCoefficientBit 0 bit = false := by
  cases bit <;> simp [signedCoefficientBit]

private theorem signedBit_high {z : ℤ} {width bit : ℕ}
    (hz : z.natAbs < 2 ^ width) (hb : width + 1 ≤ bit) :
    signedCoefficientBit z bit = false := by
  cases bit with
  | zero => omega
  | succ b =>
    change z.natAbs.testBit b = false
    exact Nat.testBit_lt_two_pow
      (hz.trans_le (Nat.pow_le_pow_right (by decide) (by omega : width ≤ b)))

/-- The atom indexed past the end of a row is absent. -/
theorem indexedSignClause_getElem?_padding {m : ℕ} (p : Fin m → Polynomial ℤ)
    (row : Fin m → SignType) (i : ℕ) (h : m ≤ i) :
    (indexedSignClause p row)[i]? = none := by
  rw [indexedSignClause, List.getElem?_ofFn, dite_eq_right (Nat.not_lt.mpr h)]

private theorem qeDNFAtomGate_absent (s : QEDNFShape) (read : ℕ → Bool)
    (row atom offset : ℕ) (h : read (s.presenceWire row) = false) :
    (qeDNFAtomGate s row atom offset).eval read = false := by
  unfold qeDNFAtomGate
  dsimp only
  split
  · split
    · exact h
    · split
      · simp only [AddressedGate.eval, h, Bool.false_and]
      · split
        · simp only [AddressedGate.eval, h, Bool.false_and]
        · rfl
  · rfl

private theorem presentCoefficient_gate (s : QEDNFShape) {read : ℕ → Bool}
    {p : Fin s.atomCount → Polynomial ℤ} {rows : List (Fin s.atomCount → SignType)}
    (banks : QEDNFBanks s read p rows) (row : Fin s.rowCount) (atom : Fin s.atomCount)
    (hrow : read (s.presenceWire row.val) = true)
    (degree : ℕ) (bit : Fin s.outputCoefficientStride) :
    ((if degree < s.coefficientCount ∧ bit.val < s.coefficientStride then
      AddressedGate.conj (s.presenceWire row.val) (s.coefficientWire atom.val degree bit.val)
      else .constant false).eval read) = signedCoefficientBit ((p atom).coeff degree) bit.val := by
  by_cases hd : degree < s.coefficientCount
  · by_cases hb : bit.val < s.coefficientStride
    · rw [ite_eq_left ⟨hd, hb⟩, AddressedGate.eval, hrow, Bool.true_and]
      exact banks.coefficient atom ⟨degree, hd⟩ ⟨bit.val, hb⟩
    · rw [ite_eq_right (fun h => hb h.2), AddressedGate.eval]
      exact (signedBit_high (banks.magnitudeBound atom degree) (Nat.le_of_not_gt hb)).symm
  · rw [ite_eq_right (fun h => hd h.1), AddressedGate.eval,
      banks.degreeBound atom degree (Nat.le_of_not_gt hd), signedBit_zero]

private theorem qeDNFAtomGate_present (s : QEDNFShape) {read : ℕ → Bool}
    {p : Fin s.atomCount → Polynomial ℤ} {rows : List (Fin s.atomCount → SignType)}
    (banks : QEDNFBanks s read p rows) (row : Fin s.rowCount) (atom : Fin s.atomCount)
    (r : Fin s.atomCount → SignType) (hr : rows[row.val]? = some r)
    (offset : Fin s.outputAtomStride) :
    (qeOutputAtomSlot s.factor s.inputWidth (some ⟨p atom, signTypeTest (r atom)⟩))[offset.val]? =
      some ((qeDNFAtomGate s row.val atom.val offset.val).eval read) := by
  have hp : read (s.presenceWire row.val) = true := by
    simp only [banks.presence row, hr, Option.isSome_some]
  unfold qeDNFAtomGate
  dsimp only
  rw [ite_eq_left atom.isLt]
  by_cases hzero : offset.val = 0
  · rw [hzero, ite_eq_left rfl, qeOutputAtomSlot_present_read, AddressedGate.eval, hp,
    Option.isSome_some]
  rw [ite_eq_right hzero]
  by_cases hlow : offset.val < 4
  · rw [ite_eq_left hlow, AddressedGate.eval, hp, Bool.true_and]
    let bit : Fin 3 := ⟨offset.val - 1, by omega⟩
    have hbit : 1 + bit.val = offset.val := by dsimp [bit]; omega
    have h := qeOutputAtomSlot_ternary_read s.factor s.inputWidth (p atom) (r atom) bit
    rw [hbit] at h
    rw [h]
    have he : bit.val = 1 ↔ offset.val = 2 := by dsimp [bit]; omega
    by_cases htwo : offset.val = 2
    · rw [ite_eq_left (he.mpr htwo), ite_eq_left htwo, (banks.sign row atom r hr).2]
    · rw [ite_eq_right (fun h => htwo (he.mp h)), ite_eq_right htwo, (banks.sign row atom r hr).1]
  rw [ite_eq_right hlow]
  let stride := s.outputCoefficientStride
  have hStride : 0 < stride := Nat.succ_pos _
  have hhigh : offset.val - 4 < (s.factor + 1) * stride := by
    have ho := offset.isLt
    change offset.val < 1 + (3 + (s.factor + 1) * stride) at ho
    omega
  let degree : Fin (s.factor + 1) := ⟨(offset.val - 4) / stride,
    (Nat.div_lt_iff_lt_mul hStride).2 hhigh⟩
  let bit : Fin stride := ⟨(offset.val - 4) % stride, Nat.mod_lt _ hStride⟩
  have hpos : 4 + (degree.val * stride + bit.val) = offset.val := by
    have h : degree.val * stride + bit.val = offset.val - 4 := by
      simpa only [degree, bit, Nat.add_comm, Nat.mul_comm] using Nat.mod_add_div (offset.val
        - 4) stride
    omega
  have h := qeOutputAtomSlot_coeff_read s.factor s.inputWidth
    ⟨p atom, signTypeTest (r atom)⟩ degree bit
  change (qeOutputAtomSlot _ _ _)[4 + (degree.val * stride + bit.val)]? = _ at h
  rw [hpos] at h
  rw [h, presentCoefficient_gate s banks row atom hp degree.val bit]

/-- The atom gate agrees with the corresponding padded slot for a stored row position. -/
theorem qeDNFAtomGate_read (s : QEDNFShape) {read : ℕ → Bool}
    {p : Fin s.atomCount → Polynomial ℤ} {rows : List (Fin s.atomCount → SignType)}
    (banks : QEDNFBanks s read p rows) (row : Fin s.rowCount) (atom : ℕ)
    (offset : Fin s.outputAtomStride) :
    (qeOutputAtomSlot s.factor s.inputWidth
      ((indexedSignDNF p rows)[row.val]?.bind (fun c => c[atom]?)))[offset.val]? =
        some ((qeDNFAtomGate s row.val atom offset.val).eval read) := by
  rw [indexedSignDNF_getElem?]
  cases hrow : rows[row.val]? with
  | none =>
    have hp : read (s.presenceWire row.val) = false := by
      simp only [banks.presence row, hrow, Option.isSome_none]
    rw [Option.map_none, Option.bind_none, qeOutputAtomSlot_none_read _ _ _ offset.isLt,
      qeDNFAtomGate_absent s read row.val atom offset.val hp]
  | some r =>
    rw [Option.map_some, Option.bind_some]
    by_cases ha : atom < s.atomCount
    · rw [indexedSignClause_getElem? p r (⟨atom, ha⟩ : Fin s.atomCount)]
      exact qeDNFAtomGate_present s banks row ⟨atom, ha⟩ r hrow offset
    · rw [indexedSignClause_getElem?_padding p r atom (Nat.le_of_not_gt ha),
        qeOutputAtomSlot_none_read _ _ _ offset.isLt]
      simp [qeDNFAtomGate, ha, AddressedGate.eval]

end RelativizedClasses
