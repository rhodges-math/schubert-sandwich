import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.RankMatchingSchedule

/-! # Gather payload bits in the order of the passing source flags -/

namespace RelativizedClasses

/-- Retain all payload registers while finding their stable source ranks. -/
abbrev compactRanks (source : LayerSchedule) (q width : ℕ) (flags payload : ℕ → AddressedGate) :
    LayerSchedule :=
  let R := rankMatchingSchedule q
  source.routeInto (R.carryAlong (2 ^ q * width)) (R.carryRoute flags payload)

/-- Use the mask and payload bit for a single source. -/
def compactTermGate (q width wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  let slot := wire / n
  let rank := slot / width
  let bit := slot % width
  let source := wire % n
  .conj (rank * n + source) ((rankMatchingSchedule q).width + (source * width + bit))

/-- One padded disjunction per output bit gathers the selected payload. -/
abbrev compactBitBank (q width : ℕ) : LayerSchedule :=
  (balancedDisjunction q).replicate (2 ^ q * width)

/-- Preserve the source order and put the selected entries in the contiguous output prefix. -/
abbrev stableCompactSchedule (source : LayerSchedule) (q width : ℕ)
    (flags payload : ℕ → AddressedGate) : LayerSchedule :=
  ((compactRanks source q width flags payload).routeInto (compactBitBank q width)
    (compactTermGate q width)).routeInto (bitSource (2 ^ q * width))
    (fun wire => .copy (wire * 2 ^ q))

private def compactArgs {q width : ℕ} (flags : Fin (2 ^ q) → Bool)
    (payload : Fin (2 ^ q * width) → Bool)
    (slot : Fin (2 ^ q * width)) (source : Fin (2 ^ q)) : Bool :=
  let bit : Fin width := ⟨slot.val % width, Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt
    slot.isLt))⟩
  let rank : Fin (2 ^ q) := ⟨slot.val / width, (Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt
    bit.isLt)).mpr slot.isLt⟩
  decide (prefixFlagCount flags source = rank.val ∧ flags source = true) &&
    payload ⟨source.val * width + bit.val, block_address_lt source bit⟩

private theorem compactTermGate_eval {q width : ℕ} (flags : Fin (2 ^ q) → Bool)
    (payload : Fin (2 ^ q * width) → Bool) (slot : Fin (2 ^ q * width))
    (source : Fin (2 ^ q)) :
    let R := rankMatchingSchedule q
    (compactTermGate q width (slot.val * 2 ^ q + source.val)).eval
      ((R.carryAlong _).contents (R.carryInputs flags payload) R.depth) =
        compactArgs flags payload slot source := by
  intro R
  have hw : 0 < width := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt slot.isLt)
  let bit : Fin width := ⟨slot.val % width, Nat.mod_lt _ hw⟩
  let rank : Fin (2 ^ q) := ⟨slot.val / width, (Nat.div_lt_iff_lt_mul hw).mpr slot.isLt⟩
  let addr : Fin (2 ^ q * 2 ^ q) := ⟨rank.val * 2 ^ q + source.val, block_address_lt rank source⟩
  let data : Fin (2 ^ q * width) := ⟨source.val * width + bit.val, block_address_lt source bit⟩
  simp only [compactTermGate, block_address_div slot source, block_address_mod slot source,
    AddressedGate.eval]
  change ((R.carryAlong _).contents (R.carryInputs flags payload) R.depth addr.val &&
    (R.carryAlong _).contents (R.carryInputs flags payload) R.depth (R.width + data.val)) =
    compactArgs flags payload slot source
  rw [R.carryAlong_core _ _ (addr.isLt.trans_le R.resultCount_le),
    R.carryAlong_retained _ _ le_rfl data, ← R.eval_eq_contents _ addr]
  rw [rankMatchingSchedule_eval]
  rfl

private theorem compactTermGate_pack {q width : ℕ} (flags : Fin (2 ^ q) → Bool)
    (payload : Fin (2 ^ q * width) → Bool) :
    let R := rankMatchingSchedule q
    (fun w : Fin (compactBitBank q width).literalCount =>
      (compactTermGate q width w.val).eval ((R.carryAlong _).contents (R.carryInputs flags
        payload) R.depth)) =
      (balancedDisjunction q).packBlocks (compactArgs flags payload) := by
  intro R
  funext wire
  obtain ⟨slot, j, h⟩ := exists_block_address wire
  simp only [LayerSchedule.packBlocks, h, block_address_div slot j, block_address_mod slot j,
    dite_eq_left j.isLt]
  exact compactTermGate_eval flags payload slot j

/-- Each output bit is present exactly when its uniquely ranked source carries that bit. -/
theorem stableCompactSchedule_eval {source : LayerSchedule} {q width : ℕ}
    {flags payload : ℕ → AddressedGate} (input : Fin source.literalCount → Bool)
    (pass : Fin (2 ^ q) → Bool) (data : Fin (2 ^ q * width) → Bool)
    (hp : ∀ j, (flags j.val).eval (source.contents input source.depth) = pass j)
    (hd : ∀ j, (payload j.val).eval (source.contents input source.depth) = data j)
    (rank : Fin (2 ^ q)) (bit : Fin width) :
    (stableCompactSchedule source q width flags payload).circuit.eval input
      ⟨rank.val * width + bit.val, block_address_lt rank bit⟩ =
      decide (∃ j : Fin (2 ^ q), prefixFlagCount pass j = rank.val ∧ pass j = true ∧
        data ⟨j.val * width + bit.val, block_address_lt j bit⟩ = true) := by
  let R := rankMatchingSchedule q
  let W := compactRanks source q width flags payload
  let slot : Fin (2 ^ q * width) := ⟨rank.val * width + bit.val, block_address_lt rank bit⟩
  let A := balancedDisjunction q
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents,
    AddressedGate.eval]
  change (W.routeInto (compactBitBank q width) (compactTermGate q width)).contents input _
    (slot.val * A.width + 0) = _
  rw [LayerSchedule.routeInto_contents]
  have hW : W.contents input W.depth = (R.carryAlong _).contents (R.carryInputs pass data)
    R.depth := by
    rw [LayerSchedule.routeCarryAlong_contents, funext hp, funext hd]
  rw [hW, compactTermGate_pack]
  let zero : Fin A.width := ⟨0, Nat.two_pow_pos _⟩
  rw [A.replicate_contents _ A.depth slot zero]
  change A.contents (compactArgs pass data slot) A.depth ((0 : Fin 1).val) = _
  rw [← A.eval_eq_contents _ (0 : Fin 1), balancedDisjunction_eval]
  have hdiv : slot.val / width = rank.val := block_address_div rank bit
  have hmod : slot.val % width = bit.val := block_address_mod rank bit
  congr 1
  apply propext
  apply exists_congr
  intro j
  simp only [compactArgs, hdiv, hmod, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

end RelativizedClasses
