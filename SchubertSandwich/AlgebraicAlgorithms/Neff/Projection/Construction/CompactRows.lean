import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.HandoffBoundary
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.Stable.Output

/-! # Stable compaction of packed real split leaves -/

namespace RelativizedClasses

open PolynomialSystems

/-- The active fractions in their original left-to-right order. -/
def neffActiveLeafRecords {n : ℕ} (records : Fin n → Option GaussianFraction) :
    List GaussianFraction :=
  (List.ofFn records).filterMap id

/-- Read the leading active bit and fraction fields from a contiguous record bank. -/
def NeffLeafRegisterReader {q n : ℕ} (read : ℕ → Bool)
    (records : Fin n → Option GaussianFraction) : Prop :=
  ∀ (row : Fin n) (bit : Fin (neffRealSplitRecordWidth q)),
    read (row.val * neffRealSplitRecordWidth q + bit.val) = neffRealSplitRecordBit (records row) bit

/-- Each leaf starts with its presence bit. -/
theorem neffRealSplitRecordBit_zero {q : ℕ} (record : Option GaussianFraction) :
    neffRealSplitRecordBit record (0 : Fin (neffRealSplitRecordWidth q)) = record.isSome := by
  cases record <;> rfl

private theorem filter_isSome_eq_map {A : Type*} (l : List (Option A)) :
    l.filter Option.isSome = (l.filterMap id).map some := by
  induction l with
  | nil => rfl
  | cons h l ih => cases h <;> simp [ih]

/-- The compacted order contains one slot for each active input record. -/
theorem neffActiveLeafRecords_length {n : ℕ} (records : Fin n → Option GaussianFraction) :
    ((List.ofFn records).filter Option.isSome).length = (neffActiveLeafRecords records).length := by
  rw [filter_isSome_eq_map, List.length_map]
  rfl

/-- The output record bank always fits in the original number of slots. -/
theorem neffActiveLeafRecords_length_le {n : ℕ} (records : Fin n → Option GaussianFraction) :
    (neffActiveLeafRecords records).length ≤ n := by
  rw [← neffActiveLeafRecords_length]
  exact (List.length_filter_le _ _).trans_eq List.length_ofFn

private theorem filter_getD_eq_filterMap_getElem? {A : Type*} (l : List (Option A)) (i : ℕ) :
    (l.filter Option.isSome).getD i none = (l.filterMap id)[i]? := by
  rw [filter_isSome_eq_map, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (l.filterMap id)[i]? <;> rfl

/-- Gather the complete records by the leading activity bits, preserving stable order. -/
abbrev neffCompactLeafRows (source : LayerSchedule) (q r : ℕ) : LayerSchedule :=
  stableCompactSchedule source r (neffRealSplitRecordWidth q)
    (fun i => .copy (i * neffRealSplitRecordWidth q)) AddressedGate.copy

private theorem neffLeafFlag {source : LayerSchedule} {q r : ℕ}
    (input : Fin source.literalCount → Bool) (records : Fin (2 ^ r) → Option GaussianFraction)
    (hRead : NeffLeafRegisterReader (q := q) (source.contents input source.depth) records)
    (i : Fin (2 ^ r)) :
    (AddressedGate.copy (i.val * neffRealSplitRecordWidth q)).eval
      (source.contents input source.depth) = (records i).isSome := by
  simpa only [AddressedGate.eval, Nat.add_zero, Fin.val_zero, neffRealSplitRecordBit_zero]
    using hRead i 0

private theorem neffActiveRank_lt {n : ℕ} (records : Fin n → Option GaussianFraction)
    {i : Fin n} (hi : (records i).isSome = true) :
    prefixFlagCount (fun j => (records j).isSome) i < (neffActiveLeafRecords records).length := by
  by_contra! h
  have hs := prefixFlagCount_getD records Option.isSome i hi none
  rw [List.getD_eq_default _ _ (by rwa [neffActiveLeafRecords_length])] at hs
  have bad := (congrArg Option.isSome hs).trans hi
  cases bad

/-- The gathered row is the matching active leaf, or the all-zero record after the last leaf. -/
theorem neffCompactLeafRows_read {source : LayerSchedule} {q r : ℕ}
    (input : Fin source.literalCount → Bool) (records : Fin (2 ^ r) → Option GaussianFraction)
    (hRead : NeffLeafRegisterReader (q := q) (source.contents input source.depth) records)
    (row : Fin (2 ^ r)) (bit : Fin (neffRealSplitRecordWidth q)) :
    let S := neffCompactLeafRows source q r
    S.contents input S.depth (row.val * neffRealSplitRecordWidth q + bit.val) =
      neffRealSplitRecordBit (neffActiveLeafRecords records)[row.val]? bit := by
  intro S
  let width := neffRealSplitRecordWidth q
  let mask := fun i : ℕ => AddressedGate.copy (i * width)
  let wire : Fin S.resultCount := ⟨row.val * width + bit.val, block_address_lt row bit⟩
  rw [← S.eval_eq_contents input wire]
  change (stableCompactSchedule source r width mask AddressedGate.copy).circuit.eval input wire = _
  have hp := neffLeafFlag input records hRead
  by_cases hr : row.val < (neffActiveLeafRecords records).length
  · have inside : row.val < ((List.ofFn records).filter Option.isSome).length :=
      by rwa [neffActiveLeafRecords_length]
    rw [stableCompactSchedule_getD (width := width) (flags := mask)
      (payload := AddressedGate.copy) input records Option.isSome neffRealSplitRecordBit none
      hp hRead row inside bit, filter_getD_eq_filterMap_getElem?]
    rfl
  · rw [List.getElem?_eq_none (Nat.le_of_not_gt hr)]
    change _ = false
    let data := (bitSource width).packBlocks (fun i => neffRealSplitRecordBit (records i))
    have hd (j : Fin (2 ^ r * width)) :
        (AddressedGate.copy j.val).eval (source.contents input source.depth) = data j := by
      obtain ⟨i, b, hj⟩ := exists_block_address j
      have he : j = ⟨i.val * width + b.val, block_address_lt i b⟩ := Fin.ext hj
      rw [he]
      simpa only [data, AddressedGate.eval, LayerSchedule.packBlocks, block_address_div i b,
        block_address_mod i b, dite_eq_left b.isLt] using hRead i b
    rw [stableCompactSchedule_eval (flags := mask) (payload := AddressedGate.copy)
      input _ data hp hd row bit]
    apply decide_eq_false
    rintro ⟨i, hRank, hPass, _⟩
    exact hr (hRank ▸ neffActiveRank_lt records hPass)

/-- The presence bits of the compacted records are an initial segment. -/
theorem neffCompactLeafRows_flag {source : LayerSchedule} {q r : ℕ}
    (input : Fin source.literalCount → Bool) (records : Fin (2 ^ r) → Option GaussianFraction)
    (hRead : NeffLeafRegisterReader (q := q) (source.contents input source.depth) records)
    (row : Fin (2 ^ r)) :
    let S := neffCompactLeafRows source q r
    S.contents input S.depth (row.val * neffRealSplitRecordWidth q) =
      decide (row.val < (neffActiveLeafRecords records).length) := by
  have h := neffCompactLeafRows_read input records hRead row 0
  simp only [Fin.val_zero, Nat.add_zero, neffRealSplitRecordBit_zero] at h
  refine h.trans ?_
  by_cases hr : row.val < (neffActiveLeafRecords records).length
  · rw [List.getElem?_eq_getElem hr]
    simp [hr]
  · rw [List.getElem?_eq_none (Nat.le_of_not_gt hr)]
    simp [hr]

end RelativizedClasses
