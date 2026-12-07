import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Carry.Reduction

/-! # Exact carry contents at each completed product layer -/

namespace RelativizedClasses

private theorem reduction_read_after {q layer wire : ℕ}
    (input : Fin (2 * 2 ^ q) → Bool) (hl : layer < 2 * q + 1)
    (hw : wire < carryWidth (2 ^ q)) :
    (carryReductionSchedule q).contents input (layer + 1) wire =
      ((carryReductionSchedule q).gate layer wire).eval
        ((carryReductionSchedule q).contents input layer) := by
  simp only [LayerSchedule.contents, hl, hw, and_self, ite_true, carryReductionSchedule]

private theorem reduction_after_load {q cutoff column : ℕ}
    (input : Fin (2 * 2 ^ q) → Bool) (hr : cutoff < 2 ^ q) (hc : column < 2 ^ q) :
    let n := 2 ^ q
    let read := (carryReductionSchedule q).contents input 0
    carryRegisterBlock n ((carryReductionSchedule q).contents input 1) cutoff column =
      if column < cutoff then CarryBlock.ofBitsOr (read column) (read (n + column)) else 1 := by
  let n := 2 ^ q
  have hg : carryWire n 1 cutoff column < carryWidth n :=
    carryWire_lt_width (by decide) (by omega) hc
  have hp : carryWire n 2 cutoff column < carryWidth n :=
    carryWire_lt_width (by decide) (by omega) hc
  have hzero : 0 < 2 * q + 1 := by omega
  change carryRegisterBlock n ((carryReductionSchedule q).contents input (0 + 1))
      cutoff column = _
  unfold carryRegisterBlock
  rw [reduction_read_after input hzero hg, reduction_read_after input hzero hp]
  exact carryLoadedBlock hr hc ((carryReductionSchedule q).contents input 0)

private theorem reduction_after_round {q level cutoff column : ℕ}
    (input : Fin (2 * 2 ^ q) → Bool) (hl : level < q)
    (hr : cutoff < 2 ^ q) (hc : column < 2 ^ q) :
    let n := 2 ^ q
    let read := (carryReductionSchedule q).contents input (2 * level + 1)
    carryRegisterBlock n ((carryReductionSchedule q).contents input (2 * (level + 1) + 1))
        cutoff column =
      carryRegisterBlock n read cutoff (2 * column) *
        carryRegisterBlock n read cutoff (2 * column + 1) := by
  let n := 2 ^ q
  let S := carryReductionSchedule q
  let first := 2 * level + 1
  let second := first + 1
  have hfirst : first < 2 * q + 1 := by dsimp [first]; omega
  have hsecond : second < 2 * q + 1 := by dsimp [first, second]; omega
  have hf (wire : ℕ) (hw : wire < carryWidth n) :
      S.contents input (first + 1) wire =
        (carryProductFirstGate n wire).eval (S.contents input first) := by
    rw [reduction_read_after input hfirst hw]
    have hm : first % 2 = 1 := by dsimp [first]; omega
    have hn : first ≠ 0 := by dsimp [first]; omega
    simp [S, carryReductionSchedule, hn, hm, n]
  have hs (wire : ℕ) (hw : wire < carryWidth n) :
      S.contents input (second + 1) wire =
        (carryProductSecondGate n wire).eval (S.contents input second) := by
    rw [reduction_read_after input hsecond hw]
    have hm : second % 2 ≠ 1 := by dsimp [first, second]; omega
    have hn : second ≠ 0 := by dsimp [first, second]; omega
    simp [S, carryReductionSchedule, hn, hm, n]
  have hrow : cutoff < n + n := by omega
  have hwidth (bank : ℕ) (hb : bank < 7) :
      carryWire n bank cutoff column < carryWidth n := carryWire_lt_width hb hrow hc
  have hcount : 2 * (level + 1) + 1 = second + 1 := by dsimp [second, first]; omega
  change carryRegisterBlock n (S.contents input (2 * (level + 1) + 1)) cutoff column =
    carryRegisterBlock n (S.contents input first) cutoff (2 * column) *
      carryRegisterBlock n (S.contents input first) cutoff (2 * column + 1)
  rw [hcount]
  unfold carryRegisterBlock
  rw [hs _ (hwidth 1 (by decide)), hs _ (hwidth 2 (by decide))]
  simp only [carryProductSecondGate, carryWire_bank hrow hc, carryWire_row hrow hc,
    carryWire_col hrow hc, AddressedGate.eval]
  rw [hf _ (hwidth 1 (by decide)), hf _ (hwidth 2 (by decide)), hf _ (hwidth 3 (by decide))]
  simp only [carryProductFirstGate, carryWire_bank hrow hc, carryWire_row hrow hc,
    carryWire_col hrow hc, AddressedGate.eval]
  rfl

/-- Every completed reduction layer contains the indexed balanced carry products. -/
theorem carryReduction_layers {q cutoff : ℕ} (input : Fin (2 * 2 ^ q) → Bool)
    (hr : cutoff < 2 ^ q) {level : ℕ} (hl : level ≤ q) {column : ℕ}
    (hc : column < 2 ^ (q - level)) :
    let n := 2 ^ q
    let S := carryReductionSchedule q
    let read := S.contents input 0
    let leaf := fun j =>
      if j < cutoff then CarryBlock.ofBitsOr (read j) (read (n + j)) else 1
    carryRegisterBlock n (S.contents input (2 * level + 1)) cutoff column =
      carryProductLevel leaf level column := by
  induction level generalizing column with
  | zero =>
    have hn : column < 2 ^ q := by simpa using hc
    exact reduction_after_load input hr hn
  | succ level ih =>
    have hn : column < 2 ^ q := hc.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
    have hdiff : q - level = q - (level + 1) + 1 := by omega
    have hzero : 2 * column < 2 ^ (q - level) := by rw [hdiff, Nat.pow_succ]; omega
    have hone : 2 * column + 1 < 2 ^ (q - level) := by rw [hdiff, Nat.pow_succ]; omega
    dsimp only
    rw [reduction_after_round input (level := level) (by omega) hr hn, carryProductLevel,
      ih (by omega) hzero, ih (by omega) hone]

end RelativizedClasses
