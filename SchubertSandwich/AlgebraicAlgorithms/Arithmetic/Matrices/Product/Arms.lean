import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Product.Routing

/-! # Correct routing and evaluation of the matrix product arms -/

namespace RelativizedClasses

/-- Every address in a bank is a block address and a local wire. -/
theorem exists_block_address {blocks width : ℕ} (a : Fin (blocks * width)) :
    ∃ (b : Fin blocks) (i : Fin width), a.val = b.val * width + i.val := by
  have hw : 0 < width := by
    by_contra! h
    have hz : width = 0 := by omega
    rw [hz, Nat.mul_zero] at a
    exact Fin.elim0 a
  refine ⟨⟨a.val / width, (Nat.div_lt_iff_lt_mul hw).mpr a.isLt⟩,
    ⟨a.val % width, Nat.mod_lt _ hw⟩, ?_⟩
  simpa only [Nat.mul_comm] using (Nat.div_add_mod a.val width).symm

/-- Each packed cell address has a row and column decomposition. -/
theorem exists_matrixCell {n : ℕ} (c : Fin (n * n)) :
    ∃ i j : Fin n, c = matrixCell i j := by
  obtain ⟨i, j, hij⟩ := exists_block_address c
  exact ⟨i, j, Fin.ext hij⟩

/-- Each product arm has an output cell and an inner index. -/
theorem exists_matrixTerm {n : ℕ} (t : Fin ((n * n) * n)) :
    ∃ i j k : Fin n, t = matrixTerm i j k := by
  obtain ⟨c, k, h⟩ := exists_block_address t
  obtain ⟨i, j, rfl⟩ := exists_matrixCell c
  exact ⟨i, j, k, Fin.ext h⟩

/-- Read one of the two words at a matrix entry from the source bank. -/
theorem matrixProductSource_read {q : ℕ} (a b : MatrixWord q)
    (i j : Fin (2 ^ q)) (s : Fin (2 * 2 ^ q)) :
    (matrixProductSource q).contents (matrixProductInputs a b) 0
      ((matrixCell i j).val * (2 * 2 ^ q) + s.val) =
      carryInputs (modularBit (a i j)) (modularBit (b i j)) s := by
  let wire : Fin (matrixProductSource q).literalCount :=
    ⟨(matrixCell i j).val * (2 * 2 ^ q) + s.val, block_address_lt (matrixCell i j) s⟩
  change (bitSource _).contents (matrixProductInputs a b) 0 wire.val = _
  rw [bitSource_contents]
  have hd := block_address_div (matrixCell i j) s
  have hm := block_address_mod (matrixCell i j) s
  have hi : (matrixCell i j).val / 2 ^ q = i.val := block_address_div i j
  have hj : (matrixCell i j).val % 2 ^ q = j.val := block_address_mod i j
  dsimp only [matrixProductInputs, wire]
  simp only [hd, hm, hi, hj]

private def matrixArmInputs {q : ℕ} (a b : MatrixWord q)
    (arm : Fin ((2 ^ q * 2 ^ q) * 2 ^ q)) : Fin (productSchedule q).literalCount → Bool :=
  let n := 2 ^ q
  have hn : 0 < n := Nat.two_pow_pos _
  have hc : arm.val / n < n * n := (Nat.div_lt_iff_lt_mul hn).mpr arm.isLt
  let i : Fin n := ⟨(arm.val / n) / n, (Nat.div_lt_iff_lt_mul hn).mpr hc⟩
  let j : Fin n := ⟨(arm.val / n) % n, Nat.mod_lt _ hn⟩
  let k : Fin n := ⟨arm.val % n, Nat.mod_lt _ hn⟩
  carryInputs (modularBit (a i k)) (modularBit (b k j))

private theorem matrixArmInputs_at {q : ℕ} (a b : MatrixWord q)
    (i j k : Fin (2 ^ q)) :
    matrixArmInputs a b (matrixTerm i j k) =
      carryInputs (modularBit (a i k)) (modularBit (b k j)) := by
  have hd : (matrixTerm i j k).val / 2 ^ q = (matrixCell i j).val :=
    block_address_div (matrixCell i j) k
  have hm : (matrixTerm i j k).val % 2 ^ q = k.val := block_address_mod (matrixCell i j) k
  have hi : (matrixCell i j).val / 2 ^ q = i.val := block_address_div i j
  have hj : (matrixCell i j).val % 2 ^ q = j.val := block_address_mod i j
  dsimp only [matrixArmInputs]
  simp only [hd, hm, hi, hj]

private theorem matrixProductArmRoute_at {q : ℕ} (a b : MatrixWord q)
    (i j k : Fin (2 ^ q)) (s : Fin (productSchedule q).width) :
    (matrixProductArmRoute q ((matrixTerm i j k).val * (productSchedule q).width + s.val)).eval
        ((matrixProductSource q).contents (matrixProductInputs a b) 0) =
      (productSchedule q).contents (matrixArmInputs a b (matrixTerm i j k)) 0 s.val := by
  have hd := block_address_div (matrixTerm i j k) s
  have hm := block_address_mod (matrixTerm i j k) s
  rw [matrixProductArmRoute, hd, hm, matrixArmInputs_at]
  have htermD : (matrixTerm i j k).val / 2 ^ q = (matrixCell i j).val :=
    block_address_div (matrixCell i j) k
  have htermM : (matrixTerm i j k).val % 2 ^ q = k.val := block_address_mod (matrixCell i j) k
  have hi : (matrixCell i j).val / 2 ^ q = i.val := block_address_div i j
  have hj : (matrixCell i j).val % 2 ^ q = j.val := block_address_mod i j
  rw [htermD, htermM, hi, hj]
  change (if s.val < 2 ^ q then AddressedGate.copy ((matrixCell i k).val * (2 * 2 ^ q) + s.val)
    else if s.val < 2 * 2 ^ q then AddressedGate.copy ((matrixCell k j).val * (2 * 2 ^ q) + s.val)
    else .constant false).eval _ = _
  rw [LayerSchedule.contents]
  change _ = if h : s.val < 2 * 2 ^ q then carryInputs
    (modularBit (a i k)) (modularBit (b k j)) ⟨s.val, h⟩ else false
  by_cases hs : s.val < 2 ^ q
  · have hs' : s.val < 2 * 2 ^ q := by omega
    rw [ite_eq_left hs, dite_eq_left hs']
    change (matrixProductSource q).contents (matrixProductInputs a b) 0
      ((matrixCell i k).val * (2 * 2 ^ q) + s.val) = _
    rw [matrixProductSource_read a b i k ⟨s.val, hs'⟩]
    simp only [carryInputs, dite_eq_left hs]
  · rw [ite_eq_right hs]
    by_cases hs' : s.val < 2 * 2 ^ q
    · rw [ite_eq_left hs', dite_eq_left hs']
      change (matrixProductSource q).contents (matrixProductInputs a b) 0
        ((matrixCell k j).val * (2 * 2 ^ q) + s.val) = _
      rw [matrixProductSource_read a b k j ⟨s.val, hs'⟩]
      simp only [carryInputs, dite_eq_right hs]
    · rw [ite_eq_right hs', dite_eq_right hs', AddressedGate.eval]

private theorem matrixArmRoute_packed {q : ℕ} (a b : MatrixWord q) :
    (fun w : Fin (matrixProductArms q).literalCount =>
      (matrixProductArmRoute q w.val).eval
        ((matrixProductSource q).contents (matrixProductInputs a b) 0)) =
      (productSchedule q).packBlocks (matrixArmInputs a b) := by
  funext w
  obtain ⟨t, s, hs⟩ := exists_block_address w
  obtain ⟨i, j, k, rfl⟩ := exists_matrixTerm t
  rw [hs, matrixProductArmRoute_at]
  have hdiv := block_address_div (matrixTerm i j k) s
  have hmod := block_address_mod (matrixTerm i j k) s
  simp only [LayerSchedule.packBlocks, hs, hdiv, hmod, LayerSchedule.contents]

/-- Every product arm exposes the exact modular product of its routed entries. -/
theorem matrixProductArm_contents {q : ℕ} (a b : MatrixWord q) (i j k s : Fin (2 ^ q)) :
    let stage := (matrixProductSource q).routeInto (matrixProductArms q) (matrixProductArmRoute q)
    stage.contents (matrixProductInputs a b) stage.depth
      ((matrixTerm i j k).val * (productSchedule q).width + s.val) =
      modularBit (a i k * b k j) s := by
  dsimp only
  rw [LayerSchedule.routeInto_contents, matrixArmRoute_packed]
  let t : Fin (productSchedule q).width := ⟨s.val, s.isLt.trans_le (productSchedule
    q).resultCount_le⟩
  change ((productSchedule q).replicate _).contents _ (productSchedule q).depth
    ((matrixTerm i j k).val * (productSchedule q).width + t.val) = _
  rw [LayerSchedule.replicate_contents, matrixArmInputs_at]
  rw [← LayerSchedule.eval_eq_contents]
  exact productSchedule_eval (a i k) (b k j) s

end RelativizedClasses
