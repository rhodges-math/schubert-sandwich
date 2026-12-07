import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.LiftBank.Operands

/-! # Exact contents at the addresses of the lifted coefficient register -/

namespace RelativizedClasses

open PolynomialSystems

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

private def liftBlockRow {q n : ℕ} (a : Fin ((n + 1) * 2 ^ q)) : Fin (n + 1) :=
  ⟨a.val / 2 ^ q, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos q)).mpr a.isLt⟩

private def liftBlockSlot {q n : ℕ} (a : Fin ((n + 1) * 2 ^ q)) : Fin (2 ^ q) :=
  ⟨a.val % 2 ^ q, Nat.mod_lt _ (Nat.two_pow_pos q)⟩

private def liftBlockArgs {m n d : ℕ} (q radix : ℕ)
    (p : Fin m → Polynomial ℤ) (s : SamplingShape m n d)
    (a : Fin ((n + 1) * 2 ^ q)) : Fin (wordSubtractSchedule q).literalCount → Bool :=
  samplingLiftOperandBits q radix p (s.rows (liftBlockRow a)) (liftBlockSlot a)

private theorem liftBankInput_matches {q m n d radix : ℕ} (p : Fin m → Polynomial ℤ)
    (s : SamplingShape m n d) (t : SamplingProjectionAddress m n d)
    (read : ℕ → Bool) (hread : SamplingLiftCoefficientReader q read p) :
    (fun i : Fin (samplingLiftBankCore q n).literalCount => (samplingLiftBankRoute q m n d radix
      ((samplingProjectionOrdinal m n d).index (s, t)).val i.val).eval read) =
      (wordSubtractSchedule q).packBlocks (liftBlockArgs q radix p s) := by
  let S := wordSubtractSchedule q
  let ordinal := ((samplingProjectionOrdinal m n d).index (s, t)).val
  funext i
  have hwidth : 0 < S.width :=
    (Nat.mul_pos (by decide) (Nat.two_pow_pos q)).trans_le S.literalCount_le
  let b : Fin ((n + 1) * 2 ^ q) := ⟨i.val / S.width,
    (Nat.div_lt_iff_lt_mul hwidth).mpr i.isLt⟩
  let j := i.val % S.width
  let row := liftBlockRow b
  let slot := liftBlockSlot b
  change (samplingLiftOperandGate q radix
    (readSamplingRowFields m (readSamplingProjectionRow m n d ordinal row.val)) slot.val j).eval
      read = if h : j < S.literalCount then liftBlockArgs q radix p s b ⟨j, h⟩ else false
  rw [readSamplingProjectionRow_fields s t row]
  by_cases h : j < S.literalCount
  · rw [dite_eq_left h]
    exact samplingLiftOperandGate_eval radix p (s.rows row) read hread slot ⟨j, h⟩
  · have hi : ¬ j < 2 * 2 ^ q := h
    have hl : ¬ j < 2 ^ q := fun hlt => hi (hlt.trans_le (by omega))
    rw [dite_eq_right h]
    unfold samplingLiftOperandGate
    rw [ite_eq_right hl, ite_eq_right hi]
    rfl

/-- The active rows are exactly the signed lifted polynomials, in contiguous coefficient order. -/
theorem samplingLiftBank_read {source : LayerSchedule} {q m n d radix : ℕ}
    (hr : 1 < radix) (input : Fin source.literalCount → Bool) (p : Fin m → Polynomial ℤ)
    (hread : SamplingLiftCoefficientReader q (source.contents input source.depth) p)
    (s : SamplingShape m n d) (t : SamplingProjectionAddress m n d)
    (row : Fin (n + 1)) (slot bit : Fin (2 ^ q)) :
    let address := ((samplingProjectionOrdinal m n d).index (s, t)).val
    let bank := samplingLiftBank source q m n d radix address
    bank.contents input bank.depth ((row.val * 2 ^ q + slot.val) * 2 ^ q + bit.val) =
      if samplingProjectionRowFresh m n d address row.val then
        modularBit ((samplingLiftPolynomial radix p (s.rows row)).coeff slot.val : Word q) bit
      else false := by
  intro address bank
  let N := 2 ^ q
  let S := wordSubtractSchedule q
  let F := source.routeInto (samplingLiftBankCore q n) (samplingLiftBankRoute q m n d radix address)
  let args := liftBlockArgs q radix p s
  let C := S.packBlocks args
  let a : Fin ((n + 1) * N) := ⟨row.val * N + slot.val, block_address_lt row slot⟩
  let b := bit.castLE S.resultCount_le
  let wire := a.val * N + bit.val
  let destination := bitSource ((n + 1) * N * N)
  let out := samplingLiftBankOutput q m n d address
  have threshold : wire < destination.literalCount := block_address_lt a bit
  have hframe : F.contents input F.depth = (samplingLiftBankCore q n).contents C S.depth := by
    dsimp only [F, address, C, args, S]
    rw [LayerSchedule.routeInto_contents, liftBankInput_matches p s t _ hread]
  change (F.routeInto destination out).contents input (F.routeInto destination out).depth wire = _
  have hout := congrFun (F.routeInto_contents destination out input) wire
  rw [hout, bitSource_contents _ ⟨wire, threshold⟩]
  change (samplingLiftBankOutput q m n d address (a.val * N + bit.val)).eval
    (F.contents input F.depth) = _
  unfold samplingLiftBankOutput
  dsimp only
  rw [block_address_div a bit, block_address_mod a bit,
    show a.val / N = row.val from block_address_div row slot]
  by_cases h : samplingProjectionRowFresh m n d address row.val
  · rw [ite_eq_left h, ite_eq_left h, AddressedGate.eval, hframe]
    change (S.replicate ((n + 1) * N)).contents (S.packBlocks args) S.depth
      (a.val * S.width + b.val) = _
    rw [S.replicate_contents args S.depth a b]
    change S.contents (args a) S.depth bit.val = _
    rw [← S.eval_eq_contents (args a) bit]
    have hrow : liftBlockRow a = row := Fin.ext (block_address_div row slot)
    have hslot : liftBlockSlot a = slot := Fin.ext (block_address_mod row slot)
    unfold args liftBlockArgs
    rw [hrow, hslot]
    exact samplingLiftWord_eval hr p (s.rows row) slot bit
  · rw [ite_eq_right h, ite_eq_right h, AddressedGate.eval]

end RelativizedClasses
