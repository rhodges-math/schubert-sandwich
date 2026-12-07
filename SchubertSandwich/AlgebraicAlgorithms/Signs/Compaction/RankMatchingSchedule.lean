import SchubertSandwich.AlgebraicAlgorithms.Algebra.PrefixCountSemantics
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Balanced.Disjunction
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Layout.CarriedRegisters

/-! # Match each stable rank to its passing input slot -/

namespace RelativizedClasses

/-- Compute every prefix flag count while saving the original flags after the count registers. -/
abbrev retainedPrefixCounts (q : ℕ) : LayerSchedule :=
  (bitSource (2 ^ q)).routeInto ((prefixCountSchedule q).carryAlong (2 ^ q))
    ((prefixCountSchedule q).carryRoute AddressedGate.copy AddressedGate.copy)

private theorem retainedPrefixCounts_word {q : ℕ} (flags : Fin (2 ^ q) → Bool)
    (source bit : Fin (2 ^ q)) :
    (retainedPrefixCounts q).contents flags (retainedPrefixCounts q).depth
      (source.val * (wordSumSchedule q).width + bit.val) =
      modularBit (prefixFlagCount flags source : ZMod (2 ^ (2 ^ q))) bit := by
  let C := prefixCountSchedule q
  let S := bitSource (2 ^ q)
  have h : (fun i : Fin (2 ^ q) => (AddressedGate.copy i.val).eval (S.contents flags 0)) = flags :=
    funext (bitSource_contents flags)
  change (S.routeInto (C.carryAlong (2 ^ q)) (C.carryRoute AddressedGate.copy
    AddressedGate.copy)).contents
    flags _ _ = _
  rw [LayerSchedule.routeCarryAlong_contents, h]
  have b : source.val * (wordSumSchedule q).width + bit.val < C.width := by
    have hb : bit.val < (wordSumSchedule q).width := bit.isLt.trans_le (wordSumSchedule
      q).resultCount_le
    exact (block_address_lt source ⟨bit.val, hb⟩).trans_le (le_max_right _ _)
  rw [C.carryAlong_core _ _ b]
  exact prefixCountSchedule_contents flags source bit

private theorem retainedPrefixCounts_flag {q : ℕ} (flags : Fin (2 ^ q) → Bool)
    (source : Fin (2 ^ q)) :
    (retainedPrefixCounts q).contents flags (retainedPrefixCounts q).depth
      ((prefixCountSchedule q).width + source.val) = flags source := by
  let C := prefixCountSchedule q
  let S := bitSource (2 ^ q)
  have h : (fun i : Fin (2 ^ q) => (AddressedGate.copy i.val).eval (S.contents flags 0)) = flags :=
    funext (bitSource_contents flags)
  change (S.routeInto (C.carryAlong (2 ^ q)) (C.carryRoute AddressedGate.copy
    AddressedGate.copy)).contents
    flags _ _ = _
  rw [LayerSchedule.routeCarryAlong_contents, h]
  exact C.carryAlong_retained flags flags le_rfl source

/-- One disjunction per requested rank and candidate source. -/
abbrev rankMismatchBank (q : ℕ) : LayerSchedule := (balancedDisjunction (q + 1)).replicate
    (2 ^ q * 2 ^ q)

/-- A candidate is disqualified by any unequal count bit or its false flag. -/
def rankMismatchRoute (q wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  let slot := wire / (2 ^ (q + 1))
  let rank := slot / n
  let source := slot % n
  let bit := wire % (2 ^ (q + 1))
  let address := source * (wordSumSchedule q).width + bit
  if bit < n then
    if rank.testBit bit then .neg address else .copy address
  else if bit = n then .neg ((prefixCountSchedule q).width + source) else .constant false

/-- For each rank and candidate slot, test whether any count bit differs or the candidate flag is
false. -/
abbrev mismatchStage (q : ℕ) : LayerSchedule :=
  (retainedPrefixCounts q).routeInto (rankMismatchBank q) (rankMismatchRoute q)

/-- The output slot (rank, source) is true precisely for the passing
source with the requested number of predecessors. -/
abbrev rankMatchingSchedule (q : ℕ) : LayerSchedule :=
  (mismatchStage q).routeInto (bitSource (2 ^ q * 2 ^ q))
    (fun wire => .neg (wire * 2 ^ (q + 1)))

private def rankMismatchInputs {q : ℕ} (flags : Fin (2 ^ q) → Bool)
    (slot : Fin (2 ^ q * 2 ^ q)) (bit : Fin (2 ^ (q + 1))) : Bool :=
  let n := 2 ^ q
  let rank := slot.val / n
  let source : Fin n := ⟨slot.val % n, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  if h : bit.val < n then
    decide (modularBit (prefixFlagCount flags source : ZMod (2 ^ n)) ⟨bit.val,
      h⟩ ≠ rank.testBit bit.val)
  else if bit.val = n then !(flags source) else false

private theorem rankMismatchRoute_eval {q : ℕ} (flags : Fin (2 ^ q) → Bool)
    (slot : Fin (2 ^ q * 2 ^ q)) (bit : Fin (2 ^ (q + 1))) :
    (rankMismatchRoute q (slot.val * 2 ^ (q + 1) + bit.val)).eval
      ((retainedPrefixCounts q).contents flags (retainedPrefixCounts q).depth) =
      rankMismatchInputs flags slot bit := by
  simp only [rankMismatchRoute, rankMismatchInputs, block_address_div slot bit,
    block_address_mod slot bit]
  let n := 2 ^ q
  let j : Fin n := ⟨slot.val % n, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  by_cases hi : bit.val < n
  · rw [ite_eq_left hi, dite_eq_left hi]
    let address := j.val * (wordSumSchedule q).width + bit.val
    let prior := (retainedPrefixCounts q).contents flags (retainedPrefixCounts q).depth
    change ((if (slot.val / n).testBit bit.val then AddressedGate.neg address else .copy
      address).eval
      prior) = decide (modularBit (prefixFlagCount flags j : ZMod (2 ^ n)) ⟨bit.val, hi⟩ ≠
        (slot.val / n).testBit bit.val)
    rw [← retainedPrefixCounts_word flags j ⟨bit.val, hi⟩]
    change ((if (slot.val / n).testBit bit.val then AddressedGate.neg address else .copy
      address).eval
      prior) = decide (prior address ≠ (slot.val / n).testBit bit.val)
    cases (slot.val / n).testBit bit.val
    · change prior address = decide (prior address ≠ false)
      cases prior address <;> decide
    · change (!prior address) = decide (prior address ≠ true)
      cases prior address <;> decide
  · rw [ite_eq_right hi, dite_eq_right hi]
    by_cases h : bit.val = n
    · rw [ite_eq_left h, ite_eq_left h, AddressedGate.eval, retainedPrefixCounts_flag flags j]
    · rw [ite_eq_right h, ite_eq_right h, AddressedGate.eval]

private theorem rankMismatch_packed {q : ℕ} (flags : Fin (2 ^ q) → Bool) :
    (fun w : Fin (rankMismatchBank q).literalCount => (rankMismatchRoute q w.val).eval
      ((retainedPrefixCounts q).contents flags (retainedPrefixCounts q).depth)) =
      (balancedDisjunction (q + 1)).packBlocks (rankMismatchInputs flags) := by
  funext w
  obtain ⟨slot, bit, h⟩ := exists_block_address w
  simp only [LayerSchedule.packBlocks, h, block_address_div slot bit, block_address_mod slot bit,
    dite_eq_left bit.isLt]
  exact rankMismatchRoute_eval flags slot bit

private theorem mismatch_exists {q : ℕ} (flags : Fin (2 ^ q) → Bool)
    (rank source : Fin (2 ^ q)) :
    let slot : Fin (2 ^ q * 2 ^ q) := ⟨rank.val * 2 ^ q + source.val, block_address_lt rank source⟩
    (∃ bit, rankMismatchInputs flags slot bit = true) ↔
      prefixFlagCount flags source ≠ rank.val ∨ flags source = false := by
  intro slot
  have hd : slot.val / (2 ^ q) = rank.val := block_address_div rank source
  have hm : slot.val % (2 ^ q) = source.val := block_address_mod rank source
  have hn : 2 ^ q < 2 ^ (q + 1) := by rw [pow_succ]; have := Nat.two_pow_pos q; omega
  simp only [rankMismatchInputs, hd, hm]
  rw [← prefixFlagCount_bit_ne_iff]
  constructor
  · rintro ⟨bit, h⟩
    by_cases hbit : bit.val < 2 ^ q
    · exact Or.inl ⟨⟨bit.val, hbit⟩, by simpa only [dite_eq_left hbit, decide_eq_true_eq] using h⟩
    · by_cases he : bit.val = 2 ^ q
      · have h' : (!flags source) = true := by
          simpa only [dite_eq_right hbit, ite_eq_left he] using h
        apply Or.inr
        cases hs : flags source
        · rfl
        · rw [hs] at h'
          cases h'
      · simp only [dite_eq_right hbit, ite_eq_right he, Bool.false_eq_true] at h
  · rintro (⟨bit, h⟩ | h)
    · exact ⟨⟨bit.val, bit.isLt.trans hn⟩, by simp only [dite_eq_left bit.isLt, decide_eq_true h]⟩
    · exact ⟨⟨2 ^ q, hn⟩, by
        simp only [dite_eq_right (Nat.lt_irrefl _), ite_true, h, Bool.not_false]⟩

/-- Rank equality and a passing flag characterize each output mask bit. -/
theorem rankMatchingSchedule_eval {q : ℕ} (flags : Fin (2 ^ q) → Bool)
    (rank source : Fin (2 ^ q)) :
    (rankMatchingSchedule q).circuit.eval flags
        ⟨rank.val * 2 ^ q + source.val, block_address_lt rank source⟩ =
      decide (prefixFlagCount flags source = rank.val ∧ flags source = true) := by
  let slot : Fin (2 ^ q * 2 ^ q) := ⟨rank.val * 2 ^ q + source.val, block_address_lt rank source⟩
  let A := balancedDisjunction (q + 1)
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents,
    AddressedGate.eval]
  change (!((mismatchStage q).contents flags (mismatchStage q).depth (slot.val * A.width + 0))) = _
  rw [LayerSchedule.routeInto_contents, rankMismatch_packed,
    A.replicate_contents _ A.depth slot ⟨0, Nat.two_pow_pos _⟩]
  change (!(A.contents _ A.depth ((0 : Fin 1).val))) = _
  rw [← A.eval_eq_contents _ (0 : Fin 1), balancedDisjunction_eval]
  have h := mismatch_exists flags rank source
  by_cases hm : ∃ bit, rankMismatchInputs flags slot bit = true
  · rw [decide_eq_true hm, Bool.not_true, decide_eq_false]
    intro ok
    rcases h.mp hm with hp | hflag
    · exact hp ok.1
    · rw [ok.2] at hflag
      cases hflag
  · rw [decide_eq_false hm, Bool.not_false, decide_eq_true]
    refine ⟨by by_contra hn; exact hm (h.mpr (Or.inl hn)), ?_⟩
    cases hflag : flags source
    · exact (hm (h.mpr (Or.inr hflag))).elim
    · rfl

end RelativizedClasses
