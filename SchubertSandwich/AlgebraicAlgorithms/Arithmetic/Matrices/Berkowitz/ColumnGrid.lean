import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.ColumnOperands

/-! # Negating the diagonal and moment columns in parallel -/

namespace PolynomialSystems.Berkowitz

open RelativizedClasses

/-- Replicate one modular subtractor for every padded pivot and column offset. -/
abbrev columnGridCore (q : ℕ) : LayerSchedule :=
  (wordSubtractSchedule q).replicate (2 ^ q * 2 ^ q)

/-- Each local subtractor receives zero and the unsigned column word. -/
def columnGridRoute (q n wire : ℕ) : AddressedGate :=
  let N := 2 ^ q
  let W := (wordSubtractSchedule q).width
  let cell := wire / W
  let j := wire % W
  if h : cell / N < N then
    if h' : N ≤ j ∧ j < 2 * N then
      unsignedColumnGate q n ⟨cell / N, h⟩ ⟨cell % N, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
        ⟨j - N, by omega⟩
    else .constant false
  else .constant false

/-- Route unsigned Berkowitz entries into the subtractors to obtain the signed column words. -/
abbrev berkowitzColumnGrid (q n : ℕ) : LayerSchedule :=
  (berkowitzMomentGrid q n).routeInto (columnGridCore q) (columnGridRoute q n)

private def columnGridSubtractionBits {q n : ℕ} (A : MatrixWord q) (hn : n ≤ 2 ^ q)
    (cell : Fin (2 ^ q * 2 ^ q)) : Fin (wordSubtractSchedule q).literalCount → Bool :=
  let N := 2 ^ q
  let r : Fin N := ⟨cell.val / N, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr cell.isLt⟩
  let e : Fin N := ⟨cell.val % N, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  carryInputs (modularBit 0) (modularBit (unsignedColumnEntry A hn r e))

private theorem columnGridRoute_packed {q n : ℕ} (A : MatrixWord q) (hn : n ≤ 2 ^ q) :
    (fun i : Fin (columnGridCore q).literalCount => (columnGridRoute q n i.val).eval
      ((berkowitzMomentGrid q n).contents (matrixWordBits A) (berkowitzMomentGrid q n).depth)) =
      (wordSubtractSchedule q).packBlocks (columnGridSubtractionBits A hn) := by
  funext i
  obtain ⟨cell, j, haddr⟩ := exists_block_address i
  let N := 2 ^ q
  have hr : cell.val / N < N := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr cell.isLt
  have hWire : i = ⟨cell.val * (wordSubtractSchedule q).width + j.val,
      block_address_lt cell j⟩ := Fin.ext haddr
  rw [hWire]
  simp only [columnGridRoute, LayerSchedule.packBlocks, block_address_div, block_address_mod]
  rw [dite_eq_left hr]
  by_cases h : j.val < 2 * N
  · change _ = dite (j.val < 2 * N) _ _
    rw [dite_eq_left h, columnGridSubtractionBits, carryInputs]
    by_cases h₁ : j.val < N
    · rw [dite_eq_right (show ¬ (N ≤ j.val ∧ j.val < 2 * N) from fun hh => Nat.not_le_of_lt
      h₁ hh.1),
        dite_eq_left h₁, AddressedGate.eval]
      simp only [modularBit, ZMod.val_zero, Nat.zero_testBit]
    · rw [dite_eq_left ⟨Nat.le_of_not_gt h₁, h⟩, dite_eq_right h₁]
      exact unsignedColumnGate_eval A hn _ _ _
  · rw [dite_eq_right (show ¬ (N ≤ j.val ∧ j.val < 2 * N) from fun hh => h hh.2),
      dite_eq_right h, AddressedGate.eval]

/-- The final registers of each subtractor give the negative column word. -/
theorem berkowitzColumnGrid_contents {q n : ℕ} (A : MatrixWord q) (hn : n ≤ 2 ^ q)
    (r e bit : Fin (2 ^ q)) :
    (berkowitzColumnGrid q n).contents (matrixWordBits A) (berkowitzColumnGrid q n).depth
      ((matrixCell r e).val * (wordSubtractSchedule q).width + bit.val) =
      modularBit (-unsignedColumnEntry A hn r e) bit := by
  rw [LayerSchedule.routeInto_contents, columnGridRoute_packed A hn]
  let j : Fin (wordSubtractSchedule q).width :=
    ⟨bit.val, bit.isLt.trans_le (wordSubtractSchedule q).resultCount_le⟩
  change (columnGridCore q).contents _ _ ((matrixCell r e).val * (wordSubtractSchedule q).width
    + j.val) = _
  rw [LayerSchedule.replicate_contents]
  have hd : (matrixCell r e).val / 2 ^ q = r.val := block_address_div r e
  have hm : (matrixCell r e).val % 2 ^ q = e.val := block_address_mod r e
  simp only [columnGridSubtractionBits, hd, hm]
  change (wordSubtractSchedule q).contents
    (carryInputs (modularBit 0) (modularBit (unsignedColumnEntry A hn r e))) _ bit.val = _
  rw [← LayerSchedule.eval_eq_contents, wordSubtractSchedule_eval, zero_sub]

end PolynomialSystems.Berkowitz
