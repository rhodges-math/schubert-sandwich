import SchubertSandwich.AlgebraicAlgorithms.Renegar.Output.QEDNFBanks
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.Stable.Output
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.Directory

/-! # Stable gathering of the accepted sign profiles -/

namespace RelativizedClasses

open PolynomialSystems Complexity

/-- A candidate consists of its acceptance flag and its derivative sign profile. -/
abbrev QESignCandidate (atoms : ℕ) := Bool × (Fin atoms → SignType)

/-- Accepted rows are kept in the same order as their source candidates. -/
def qeAcceptedRows {atoms count : ℕ} (items : Fin count → QESignCandidate atoms) :
    List (Fin atoms → SignType) :=
  ((List.ofFn items).filter Prod.fst).map Prod.snd

/-- Stable compaction represents exactly the source rows whose acceptance flag is set. -/
theorem mem_qeAcceptedRows {atoms count : ℕ} (items : Fin count → QESignCandidate atoms)
    (r : Fin atoms → SignType) :
    r ∈ qeAcceptedRows items ↔ ∃ j, (items j).1 = true ∧ (items j).2 = r := by
  unfold qeAcceptedRows
  constructor
  · intro hr
    obtain ⟨a, ha, hre⟩ := List.mem_map.mp hr
    obtain ⟨hay, hp⟩ := List.mem_filter.mp ha
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp hay
    exact ⟨j, hj.symm ▸ hp, hj.symm ▸ hre⟩
  · rintro ⟨j, hp, rfl⟩
    exact List.mem_map.mpr ⟨items j, List.mem_filter.mpr
      ⟨List.mem_ofFn.mpr ⟨j, rfl⟩, hp⟩, rfl⟩

/-- The compact bank has no more rows than the input table. -/
theorem qeAcceptedRows_length_le {atoms count : ℕ} (items : Fin count → QESignCandidate atoms) :
    (qeAcceptedRows items).length ≤ count := by
  simpa only [qeAcceptedRows, List.length_map, List.length_ofFn] using
    List.length_filter_le Prod.fst (List.ofFn items)

/-- The accepted list has at most as many rows as the unpadded prefix. -/
theorem qeAcceptedRows_length_le_of_padding {atoms count limit : ℕ}
    (items : Fin count → QESignCandidate atoms) (hPad : ∀ i, limit ≤ i.val → (items i).1 = false) :
    (qeAcceptedRows items).length ≤ limit := by
  let source := List.ofFn items
  have hDrop : (source.drop limit).filter Prod.fst = [] := by
    rw [List.filter_eq_nil_iff]
    intro item hMem hTrue
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hMem
    rw [List.getElem_drop, List.getElem_ofFn] at hTrue
    have hz := hPad ⟨limit + i, by
      have h := hi
      simp only [List.length_drop, source, List.length_ofFn] at h
      omega⟩ (Nat.le_add_right _ _)
    rw [hz] at hTrue
    cases hTrue
  change ((source.filter Prod.fst).map Prod.snd).length ≤ limit
  rw [List.length_map, ← List.take_append_drop limit source, List.filter_append, hDrop,
    List.append_nil]
  exact (List.length_filter_le _ _).trans (by rw [List.length_take]; exact min_le_left _ _)

/-- A retained row has a set presence bit followed by its pairs of sign flags. -/
def qeRetainedRowBits {atoms : ℕ} (r : Fin atoms → SignType) (j : Fin (1 + 2 * atoms)) :
    Bool :=
  if j.val = 0 then true
  else
    let k := (j.val - 1) / 2
    if h : k < atoms then
      decide (r ⟨k, h⟩ = if (j.val - 1) % 2 = 0 then .pos else .zero)
    else false

/-- The output encoder and the compaction bank use the same sign flag order. -/
theorem qeRetainedRowBits_tag {atoms : ℕ} (r : Fin atoms → SignType)
    (i : Fin atoms) (tag : Fin 2) :
    qeRetainedRowBits r ⟨1 + (2 * i.val + tag.val), by
      have h := block_address_lt i tag
      rw [Nat.mul_comm] at h
      omega⟩ =
      decide (r i = if tag.val = 0 then .pos else .zero) := by
  have hd := block_address_div i tag
  have hm := block_address_mod i tag
  rw [Nat.mul_comm] at hd hm
  simp only [qeRetainedRowBits, Nat.add_sub_cancel_left, hd, hm, dite_eq_left i.isLt]
  rw [ite_eq_right (by omega)]

private theorem prefixRank_lt_filterLength {q atoms : ℕ}
    (items : Fin (2 ^ q) → QESignCandidate atoms) {i : Fin (2 ^ q)}
    (hi : (items i).1 = true) :
    prefixFlagCount (fun j => (items j).1) i < (qeAcceptedRows items).length := by
  by_contra! h
  have hbits := prefixFlagCount_getD items Prod.fst i hi (false, fun _ => .neg)
  rw [List.getD_eq_default _ _ (by simpa only [qeAcceptedRows, List.length_map] using h)] at hbits
  have bad : false = true := (congrArg Prod.fst hbits).trans hi
  contradiction

/-- The compacted rows can feed the final bank through their fixed slot addresses. -/
theorem qeCompactSignRows_eval {q atoms : ℕ} {source : LayerSchedule}
    {flags payload : ℕ → AddressedGate} (input : Fin source.literalCount → Bool)
    (items : Fin (2 ^ q) → QESignCandidate atoms)
    (hp : ∀ i : Fin (2 ^ q),
      (flags i.val).eval (source.contents input source.depth) = (items i).1)
    (hd : ∀ (i : Fin (2 ^ q)) (bit : Fin (1 + 2 * atoms)), (items i).1 = true →
      (payload (i.val * (1 + 2 * atoms) + bit.val)).eval (source.contents input source.depth) =
        qeRetainedRowBits (items i).2 bit)
    (row : Fin (2 ^ q)) (bit : Fin (1 + 2 * atoms)) :
    (stableCompactSchedule source q (1 + 2 * atoms) flags payload).circuit.eval input
      ⟨row.val * (1 + 2 * atoms) + bit.val, block_address_lt row bit⟩ =
    (((qeAcceptedRows items)[row.val]?).map (fun r => qeRetainedRowBits r bit)).getD false := by
  let width := 1 + 2 * atoms
  let actual (i : Fin (2 ^ q * width)) := (payload i.val).eval (source.contents input source.depth)
  let accepted := (List.ofFn items).filter Prod.fst
  let default : QESignCandidate atoms := (false, fun _ => .neg)
  rw [stableCompactSchedule_eval input (fun j => (items j).1) actual hp (fun _ => rfl) row bit]
  by_cases hRow : row.val < accepted.length
  · have hRead :
        (((qeAcceptedRows items)[row.val]?).map (fun r => qeRetainedRowBits r bit)).getD false =
          qeRetainedRowBits (accepted.getD row.val default).2 bit := by
      unfold qeAcceptedRows
      rw [List.getElem?_map, List.getElem?_eq_getElem hRow, List.getD_eq_getElem _ _ hRow]
      rfl
    rw [hRead]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨j, hj, hPass, hBit⟩
      have hItem := prefixFlagCount_getD items Prod.fst j hPass default
      rw [hj] at hItem
      exact (congrArg (fun x : QESignCandidate atoms => qeRetainedRowBits x.2 bit) hItem).trans
        ((hd j bit hPass).symm.trans hBit)
    · intro hBit
      obtain ⟨j, hj, hPass, hLength⟩ :=
        exists_source_of_filterIndex Prod.fst (List.ofFn items) row.val hRow
      let i : Fin (2 ^ q) := ⟨j, by simpa only [List.length_ofFn] using hj⟩
      have hItem : (List.ofFn items)[j] = items i := List.getElem_ofFn _
      have hi : (items i).1 = true := hItem ▸ hPass
      have hRank : prefixFlagCount (fun k => (items k).1) i = row.val :=
        (prefixFlagCount_of_predicate items Prod.fst i).trans hLength
      have hGet := prefixFlagCount_getD items Prod.fst i hi default
      rw [hRank] at hGet
      refine ⟨i, hRank, hi, (hd i bit hi).trans ?_⟩
      exact (congrArg (fun x : QESignCandidate atoms => qeRetainedRowBits x.2 bit)
        hGet).symm.trans hBit
  · have hlo : (qeAcceptedRows items).length ≤ row.val := by
      simpa only [qeAcceptedRows, List.length_map] using (Nat.le_of_not_gt hRow)
    rw [List.getElem?_eq_none hlo]
    apply decide_eq_false
    rintro ⟨i, hRank, hPass, _⟩
    exact (Nat.not_lt.mpr hlo) (hRank ▸ prefixRank_lt_filterLength items hPass)

end RelativizedClasses
