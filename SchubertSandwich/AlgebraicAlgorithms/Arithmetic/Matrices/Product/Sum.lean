import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Product.Arms

/-! # Exact modular matrix multiplication by parallel product and sum banks -/

namespace RelativizedClasses

private def matrixSumValues {q : ℕ} (a b : MatrixWord q) (i j : Fin (2 ^ q)) (k : ℕ) :
    ZMod (2 ^ (2 ^ q)) :=
  if h : k < 2 ^ q then a i ⟨k, h⟩ * b ⟨k, h⟩ j else 0

private def matrixSumInputs {q : ℕ} (a b : MatrixWord q) (c : Fin (2 ^ q * 2 ^ q)) :
    Fin (wordSumSchedule q).literalCount → Bool :=
  let n := 2 ^ q
  have hn : 0 < n := Nat.two_pow_pos _
  let i : Fin n := ⟨c.val / n, (Nat.div_lt_iff_lt_mul hn).mpr c.isLt⟩
  let j : Fin n := ⟨c.val % n, Nat.mod_lt _ hn⟩
  wordSumInputs (matrixSumValues a b i j)

private theorem matrixSumInputs_at {q : ℕ} (a b : MatrixWord q) (i j : Fin (2 ^ q)) :
    matrixSumInputs a b (matrixCell i j) = wordSumInputs (matrixSumValues a b i j) := by
  simp only [matrixSumInputs, matrixCell, block_address_div i j, block_address_mod i j]

private theorem wordSumInputs_lookup {q : ℕ} (values : ℕ → ZMod (2 ^ (2 ^ q)))
    (k : Fin (2 ^ q)) (s : Fin (carryAdderSchedule q).width) :
    wordSumInputs values ⟨k.val * (carryAdderSchedule q).width + s.val, block_address_lt k s⟩ =
      if h : s.val < 2 ^ q then modularBit (values k.val) ⟨s.val, h⟩ else false := by
  simp only [wordSumInputs, LayerSchedule.packBlocks, block_address_div k s, block_address_mod k s]
  by_cases hs : s.val < 2 ^ q
  · have hs' : s.val < (carryAdderSchedule q).literalCount :=
      show s.val < 2 * 2 ^ q by omega
    rw [dite_eq_left hs', dite_eq_left hs]
    simp only [carryInputs, dite_eq_left hs]
  · rw [dite_eq_right hs]
    by_cases hs' : s.val < (carryAdderSchedule q).literalCount
    · rw [dite_eq_left hs']
      simp only [carryInputs, dite_eq_right hs]
    · rw [dite_eq_right hs']

private theorem matrixSumRoute_packed {q : ℕ} (a b : MatrixWord q) :
    let stage := (matrixProductSource q).routeInto (matrixProductArms q) (matrixProductArmRoute q)
    (fun w : Fin (matrixProductSums q).literalCount =>
      (matrixProductSumRoute q w.val).eval (stage.contents (matrixProductInputs a b) stage.depth)) =
      (wordSumSchedule q).packBlocks (matrixSumInputs a b) := by
  dsimp only
  funext w
  obtain ⟨c, r, he⟩ := exists_block_address w
  obtain ⟨i, j, rfl⟩ := exists_matrixCell c
  have hr : r.val < 2 ^ q * (carryAdderSchedule q).width := r.isLt
  obtain ⟨k, s, hs⟩ := exists_block_address
    (⟨r.val, hr⟩ : Fin (2 ^ q * (carryAdderSchedule q).width))
  have hd := block_address_div (matrixCell i j) r
  have hm := block_address_mod (matrixCell i j) r
  have hrd := block_address_div k s
  have hrm := block_address_mod k s
  have hrL : r.val < (wordSumSchedule q).literalCount := r.isLt
  have hR : r = ⟨k.val * (carryAdderSchedule q).width + s.val, block_address_lt k s⟩ := Fin.ext hs
  have hC : (⟨(matrixCell i j).val, (matrixCell i j).isLt⟩ : Fin (2 ^ q * 2 ^ q)) = matrixCell i j
    := rfl
  simp only [matrixProductSumRoute, LayerSchedule.packBlocks, he, hd, hm, dite_eq_left hrL]
  rw [hC, matrixSumInputs_at]
  change (if r.val % (carryAdderSchedule q).width < 2 ^ q then
      AddressedGate.copy (((matrixCell i j).val * 2 ^ q + r.val / (carryAdderSchedule q).width) *
        (productSchedule q).width + r.val % (carryAdderSchedule q).width)
    else .constant false).eval _ = wordSumInputs (matrixSumValues a b i j) r
  rw [hR, hrd, hrm]
  rw [wordSumInputs_lookup]
  by_cases h : s.val < 2 ^ q
  · rw [ite_eq_left h, dite_eq_left h]
    have hv : matrixSumValues a b i j k.val = a i k * b k j := dite_eq_left k.isLt
    rw [hv]
    exact matrixProductArm_contents a b i j k ⟨s.val, h⟩
  · rw [ite_eq_right h, dite_eq_right h]
    rfl

/-- The selected summation word is the corresponding entry of the modular
matrix product. -/
theorem matrixProductSchedule_contents {q : ℕ} (a b : MatrixWord q) (i j s : Fin (2 ^ q)) :
    (matrixProductSchedule q).contents (matrixProductInputs a b) (matrixProductSchedule q).depth
      ((matrixCell i j).val * (wordSumSchedule q).width + s.val) = modularBit ((a * b) i j) s := by
  rw [LayerSchedule.routeInto_contents, matrixSumRoute_packed]
  let bit : Fin (wordSumSchedule q).width := ⟨s.val, s.isLt.trans_le (wordSumSchedule
    q).resultCount_le⟩
  change ((wordSumSchedule q).replicate _).contents _ (wordSumSchedule q).depth
    ((matrixCell i j).val * (wordSumSchedule q).width + bit.val) = _
  rw [LayerSchedule.replicate_contents, matrixSumInputs_at, ← LayerSchedule.eval_eq_contents,
    wordSumSchedule_eval, Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range]
  apply congrArg (fun x => modularBit x s)
  apply Finset.sum_congr rfl
  intro k _
  exact dite_eq_left k.isLt

end RelativizedClasses
