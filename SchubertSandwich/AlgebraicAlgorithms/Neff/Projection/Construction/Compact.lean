import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Construction.CompactRows

/-! # The compacted split leaves and their natural count -/

namespace RelativizedClasses

open PolynomialSystems

private abbrev Word (r : ℕ) := ZMod (2 ^ (2 ^ r))

/-- Each active row contributes one low bit to the balanced count. -/
def neffLeafCountRoute (q r wire : ℕ) : AddressedGate :=
  let w := (carryAdderSchedule r).width
  if wire % w = 0 then .copy (wire / w * neffRealSplitRecordWidth q) else .constant false

/-- Sum the activity bits and retain every compacted record. -/
abbrev neffLeafCountStage (source : LayerSchedule) (q r : ℕ) : LayerSchedule :=
  let C := neffCompactLeafRows source q r
  let A := wordSumSchedule r
  C.routeInto (A.carryAlong (2 ^ r * neffRealSplitRecordWidth q))
    (A.carryRoute (neffLeafCountRoute q r) AddressedGate.copy)

/-- Present the count in the fraction word width, then copy the padded record bank. -/
def neffLeafOutputRoute (q r wire : ℕ) : AddressedGate :=
  if wire < 2 ^ q then
    if wire < 2 ^ r then .copy wire else .constant false
  else .copy ((wordSumSchedule r).width + (wire - 2 ^ q))

/-- The output is one count word followed by the stable, zero-padded leaf records. -/
abbrev neffCompactLeaves (source : LayerSchedule) (q r : ℕ) : LayerSchedule :=
  (neffLeafCountStage source q r).routeInto
    (bitSource (2 ^ q + 2 ^ r * neffRealSplitRecordWidth q)) (neffLeafOutputRoute q r)

private def leafCountSummand (r total i : ℕ) : Word r := if i < total then 1 else 0

private theorem neffLeafCountRoute_packed {source : LayerSchedule} {q r : ℕ}
    (input : Fin source.literalCount → Bool) (records : Fin (2 ^ r) → Option GaussianFraction)
    (hRead : NeffLeafRegisterReader (q := q) (source.contents input source.depth) records) :
    let C := neffCompactLeafRows source q r
    (fun wire : Fin (wordSumSchedule r).literalCount =>
      (neffLeafCountRoute q r wire.val).eval (C.contents input C.depth)) =
        wordSumInputs (leafCountSummand r (neffActiveLeafRecords records).length) := by
  intro C
  funext wire
  obtain ⟨row, bit, hwire⟩ := exists_block_address wire
  have he : wire = ⟨row.val * (carryAdderSchedule r).width + bit.val,
      block_address_lt row bit⟩ := Fin.ext hwire
  rw [he, wordSumInputs_bit]
  simp only [neffLeafCountRoute, block_address_div row bit, block_address_mod row bit]
  by_cases hb : bit.val = 0
  · have hi : bit.val < 2 ^ r := hb ▸ Nat.two_pow_pos r
    rw [ite_eq_left hb, AddressedGate.eval, neffCompactLeafRows_flag input records hRead row,
      dite_eq_left hi]
    by_cases hr : row.val < (neffActiveLeafRecords records).length
    · simp [leafCountSummand, hr, modularBit_one, hb]
    · simp [leafCountSummand, hr, modularBit]
  · rw [ite_eq_right hb, AddressedGate.eval]
    by_cases hi : bit.val < 2 ^ r
    · rw [dite_eq_left hi]
      by_cases hr : row.val < (neffActiveLeafRecords records).length
      · simp [leafCountSummand, hr, modularBit_one, hb]
      · simp [leafCountSummand, hr, modularBit]
    · rw [dite_eq_right hi]

private theorem leafCountSummand_sum (r total : ℕ) (h : total ≤ 2 ^ r) :
    (∑ j ∈ Finset.range (2 ^ r), leafCountSummand r total j) = (total : Word r) := by
  calc
    _ = ∑ j ∈ Finset.range total, leafCountSummand r total j := by
      symm
      apply Finset.sum_subset (Finset.range_mono h)
      intro j _ hj
      exact ite_eq_right (fun hlt => hj (Finset.mem_range.mpr hlt))
    _ = ∑ _j ∈ Finset.range total, (1 : Word r) :=
      Finset.sum_congr rfl fun j hj => ite_eq_left (Finset.mem_range.mp hj)
    _ = _ := by simp

private theorem neffLeafCountStage_count {source : LayerSchedule} {q r : ℕ}
    (input : Fin source.literalCount → Bool) (records : Fin (2 ^ r) → Option GaussianFraction)
    (hRead : NeffLeafRegisterReader (q := q) (source.contents input source.depth) records)
    (bit : Fin (2 ^ r)) :
    let D := neffLeafCountStage source q r
    D.contents input D.depth bit.val = (neffActiveLeafRecords records).length.testBit bit.val := by
  intro D
  let C := neffCompactLeafRows source q r
  let A := wordSumSchedule r
  change (C.routeInto (A.carryAlong _) (A.carryRoute (neffLeafCountRoute q r)
    AddressedGate.copy)).contents input _ bit.val = _
  have hBit : bit.val < A.width := bit.isLt.trans_le A.resultCount_le
  rw [LayerSchedule.routeCarryAlong_contents, LayerSchedule.carryAlong_core _ _ _ hBit,
    neffLeafCountRoute_packed input records hRead, ← A.eval_eq_contents _ bit,
    wordSumSchedule_eval, leafCountSummand_sum _ _ (neffActiveLeafRecords_length_le records),
    modularBit_natCast]

/-- The leading word contains every low bit of the exact number of active records. -/
theorem neffCompactLeaves_count {source : LayerSchedule} {q r : ℕ}
    (input : Fin source.literalCount → Bool) (records : Fin (2 ^ r) → Option GaussianFraction)
    (hRead : NeffLeafRegisterReader (q := q) (source.contents input source.depth) records)
    (bit : Fin (2 ^ q)) :
    let S := neffCompactLeaves source q r
    S.contents input S.depth bit.val = (neffActiveLeafRecords records).length.testBit bit.val := by
  intro S
  let D := neffLeafCountStage source q r
  let T := bitSource (2 ^ q + 2 ^ r * neffRealSplitRecordWidth q)
  let j : Fin T.literalCount := bit.castLE (Nat.le_add_right _ _)
  change (D.routeInto T (neffLeafOutputRoute q r)).contents input _ j.val = _
  rw [LayerSchedule.routeInto_contents, bitSource_contents _ j]
  change (neffLeafOutputRoute q r bit.val).eval (D.contents input D.depth) = _
  rw [neffLeafOutputRoute, ite_eq_left bit.isLt]
  by_cases hb : bit.val < 2 ^ r
  · rw [ite_eq_left hb, AddressedGate.eval]
    exact neffLeafCountStage_count input records hRead ⟨bit.val, hb⟩
  · rw [ite_eq_right hb, AddressedGate.eval]
    have h := (neffActiveLeafRecords_length_le records).trans_lt (Nat.lt_two_pow_self (n := 2 ^ r))
    exact (Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by decide)
      (Nat.le_of_not_gt hb)))).symm

/-- The suffix preserves the ordered active prefix and zero padding of the compacted records. -/
theorem neffCompactLeaves_records {source : LayerSchedule} {q r : ℕ}
    (input : Fin source.literalCount → Bool) (records : Fin (2 ^ r) → Option GaussianFraction)
    (hRead : NeffLeafRegisterReader (q := q) (source.contents input source.depth) records)
    (row : Fin (2 ^ r)) (bit : Fin (neffRealSplitRecordWidth q)) :
    let S := neffCompactLeaves source q r
    S.contents input S.depth (2 ^ q + (row.val * neffRealSplitRecordWidth q + bit.val)) =
      neffRealSplitRecordBit (neffActiveLeafRecords records)[row.val]? bit := by
  intro S
  let C := neffCompactLeafRows source q r
  let A := wordSumSchedule r
  let D := neffLeafCountStage source q r
  let width := neffRealSplitRecordWidth q
  let T := bitSource (2 ^ q + 2 ^ r * width)
  let p : Fin (2 ^ r * width) := ⟨row.val * width + bit.val, block_address_lt row bit⟩
  let j : Fin T.literalCount := ⟨2 ^ q + p.val, Nat.add_lt_add_left p.isLt _⟩
  change (D.routeInto T (neffLeafOutputRoute q r)).contents input _ j.val = _
  rw [LayerSchedule.routeInto_contents, bitSource_contents _ j]
  change (neffLeafOutputRoute q r (2 ^ q + p.val)).eval (D.contents input D.depth) = _
  rw [neffLeafOutputRoute, ite_eq_right (not_lt_of_ge (Nat.le_add_right _ _)),
    Nat.add_sub_cancel_left, AddressedGate.eval]
  change (C.routeInto (A.carryAlong _) (A.carryRoute (neffLeafCountRoute q r)
    AddressedGate.copy)).contents input _ (A.width + p.val) = _
  rw [LayerSchedule.routeCarryAlong_contents, LayerSchedule.carryAlong_retained _ _ _ le_rfl p]
  exact neffCompactLeafRows_read input records hRead row bit

end RelativizedClasses
