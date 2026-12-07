import SchubertSandwich.AlgebraicAlgorithms.Renegar.Output.QEDNFSlotRead

/-! # The output layer writes exactly the padded disjunctive normal form -/

namespace RelativizedClasses

open PolynomialSystems

private theorem outputAtomStride_pos (s : QEDNFShape) : 0 < s.outputAtomStride := by
  change 0 < 1 + (3 + (s.factor + 1) * s.outputCoefficientStride)
  omega

private theorem outputClauseStride_pos (s : QEDNFShape) : 0 < s.outputClauseStride := by
  change 0 < 1 + s.factor * s.outputAtomStride
  omega

private theorem qeDNFClauseGate_read (s : QEDNFShape) {read : ℕ → Bool}
    {p : Fin s.atomCount → Polynomial ℤ} {rows : List (Fin s.atomCount → SignType)}
    (banks : QEDNFBanks s read p rows) (row : Fin s.factor) (offset : Fin s.outputClauseStride) :
    ((indexedSignDNF p rows).outputWord s.factor s.inputWidth)[
        row.val * s.outputClauseStride + offset.val]? =
      some ((qeDNFClauseGate s row.val offset.val).eval read) := by
  have shape (h : ¬row.val < s.rowCount) : rows[row.val]? = none :=
    List.getElem?_eq_none (banks.rowBound.trans (Nat.le_of_not_gt h))
  by_cases hzero : offset.val = 0
  · rw [hzero, Nat.add_zero]
    have h := (indexedSignDNF p rows).outputWord_clausePresent s.factor s.inputWidth row
    change ((indexedSignDNF p rows).outputWord s.factor s.inputWidth)[
      row.val * s.outputClauseStride]? = _ at h
    rw [h, indexedSignDNF_getElem?, Option.isSome_map]
    unfold qeDNFClauseGate
    by_cases hrow : row.val < s.rowCount
    · rw [ite_eq_left hrow, ite_eq_left rfl, AddressedGate.eval]
      exact congrArg some (banks.presence ⟨row.val, hrow⟩).symm
    · rw [ite_eq_right hrow, AddressedGate.eval, shape hrow, Option.isSome_none]
  have hwidth : offset.val - 1 < s.factor * s.outputAtomStride := by
    have ht := offset.isLt
    change offset.val < 1 + s.factor * s.outputAtomStride at ht
    omega
  let atom : Fin s.factor := ⟨(offset.val - 1) / s.outputAtomStride,
    (Nat.div_lt_iff_lt_mul (outputAtomStride_pos s)).mpr hwidth⟩
  let bit : Fin s.outputAtomStride := ⟨(offset.val - 1) % s.outputAtomStride,
    Nat.mod_lt _ (outputAtomStride_pos s)⟩
  have hs : 1 + atom.val * s.outputAtomStride + bit.val = offset.val := by
    have h : atom.val * s.outputAtomStride + bit.val = offset.val - 1 := by
      simpa only [atom, bit, Nat.add_comm, Nat.mul_comm] using
        Nat.mod_add_div (offset.val - 1) s.outputAtomStride
    omega
  have hat := (indexedSignDNF p rows).outputWord_atomSlot s.factor s.inputWidth
    row atom bit.isLt
  change ((indexedSignDNF p rows).outputWord s.factor s.inputWidth)[
      row.val * s.outputClauseStride + (1 + atom.val * s.outputAtomStride + bit.val)]? = _ at hat
  rw [hs] at hat
  rw [hat]
  unfold qeDNFClauseGate
  by_cases hrow : row.val < s.rowCount
  · rw [ite_eq_left hrow, ite_eq_right hzero]
    exact qeDNFAtomGate_read s banks ⟨row.val, hrow⟩ atom.val bit
  · rw [ite_eq_right hrow, AddressedGate.eval, indexedSignDNF_getElem?, shape hrow]
    exact qeOutputAtomSlot_none_read _ _ _ bit.isLt

private theorem qeDNFOutputGate_read (s : QEDNFShape) {read : ℕ → Bool}
    {p : Fin s.atomCount → Polynomial ℤ} {rows : List (Fin s.atomCount → SignType)}
    (banks : QEDNFBanks s read p rows) (i : Fin s.outputLength) :
    ((indexedSignDNF p rows).outputWord s.factor s.inputWidth)[i.val]? =
      some ((qeDNFOutputGate s i.val).eval read) := by
  let width := s.outputClauseStride
  let row : Fin s.factor := ⟨i.val / width,
    (Nat.div_lt_iff_lt_mul (outputClauseStride_pos s)).mpr i.isLt⟩
  let offset : Fin width := ⟨i.val % width, Nat.mod_lt _ (outputClauseStride_pos s)⟩
  have haddr : row.val * width + offset.val = i.val := by
    simpa only [row, offset, Nat.add_comm, Nat.mul_comm] using Nat.mod_add_div i.val width
  have h := qeDNFClauseGate_read s banks row offset
  rw [haddr] at h
  exact h

/-- The last layer returns the existing output word, including all padding. -/
theorem qeDNFOutputSchedule_eval (source : LayerSchedule) (s : QEDNFShape)
    (input : Fin source.literalCount → Bool) (p : Fin s.atomCount → Polynomial ℤ)
    (rows : List (Fin s.atomCount → SignType))
    (banks : QEDNFBanks s (source.contents input source.depth) p rows) :
    List.ofFn ((qeDNFOutputSchedule source s).circuit.eval input) =
      (indexedSignDNF p rows).outputWord s.factor s.inputWidth := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_ofFn]
  by_cases hi : i < s.outputLength
  · rw [dite_eq_left hi]
    let j : Fin s.outputLength := ⟨i, hi⟩
    change some ((qeDNFOutputSchedule source s).circuit.eval input j) = _
    rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents,
      bitSource_contents _ j]
    exact (qeDNFOutputGate_read s banks j).symm
  · rw [dite_eq_right hi]
    exact (List.getElem?_eq_none (by rw [s.outputLength_eq]; omega)).symm

end RelativizedClasses
