import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.SignTensor.WordRouting
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.SignTensor.Matrix
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Padded.DeterminantCircuit
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.PowerLayout

/-! # Exact bit values of the padded tensor query matrix -/

namespace RelativizedClasses

open Matrix
open scoped Kronecker

private theorem tensorWordSource_left {q : ℕ} (A B : MatrixWord q) (i : Fin (matrixBitWidth q)) :
    (signTensorWordSource q).contents (carryInputs (matrixWordBits A) (matrixWordBits B)) 0 i.val =
      matrixWordBits A i := by
  rw [bitSource_contents (i := ⟨i.val, i.isLt.trans_le (Nat.le_mul_of_pos_left _ (by decide))⟩)]
  exact dite_eq_left i.isLt

private theorem tensorWordSource_right {q : ℕ} (A B : MatrixWord q) (i : Fin (matrixBitWidth q)) :
    (signTensorWordSource q).contents (carryInputs (matrixWordBits A) (matrixWordBits B)) 0
      (matrixBitWidth q + i.val) = matrixWordBits B i := by
  rw [bitSource_contents (i := ⟨_, by have hi := i.isLt; omega⟩)]
  simp only [carryInputs, dite_eq_right (show ¬ matrixBitWidth q + i.val < matrixBitWidth q by
    omega),
    Nat.add_sub_cancel_left]

private def tensorWordDiv {q : ℕ} (x : Fin (2 ^ q)) (r : ℕ) : Fin (2 ^ q) :=
  ⟨x.val / r, (Nat.div_le_self _ _).trans_lt x.isLt⟩

private def tensorWordMod {q : ℕ} (x : Fin (2 ^ q)) {r : ℕ}
    (h : 0 < r) (h' : r ≤ 2 ^ q) : Fin (2 ^ q) :=
  ⟨x.val % r, (Nat.mod_lt _ h).trans_le h'⟩

private def tensorWordOperands {q right : ℕ} (h : 0 < right) (h' : right ≤ 2 ^ q)
    (A B : MatrixWord q) (cell : Fin (2 ^ q * 2 ^ q)) :
    Fin (productSchedule q).literalCount → Bool :=
  let row : Fin (2 ^ q) := ⟨cell.val / 2 ^ q, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    cell.isLt⟩
  let col : Fin (2 ^ q) := ⟨cell.val % 2 ^ q, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  carryInputs (modularBit (A (tensorWordDiv row right) (tensorWordDiv col right)))
    (modularBit (B (tensorWordMod row h h') (tensorWordMod col h h')))

private theorem tensorWordOperands_eval {q right : ℕ} (h : 0 < right) (h' : right ≤ 2 ^ q)
    (A B : MatrixWord q) (row col bit : Fin (2 ^ q)) :
    (productSchedule q).circuit.eval (tensorWordOperands h h' A B (matrixCell row col)) bit =
    modularBit (A (tensorWordDiv row right) (tensorWordDiv col right) *
      B (tensorWordMod row h h') (tensorWordMod col h h')) bit := by
  have hd : (matrixCell row col).val / 2 ^ q = row.val := block_address_div row col
  have hm : (matrixCell row col).val % 2 ^ q = col.val := block_address_mod row col
  have he :
      (⟨(matrixCell row col).val / 2 ^ q, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
        (matrixCell row col).isLt⟩ : Fin (2 ^ q)) = row := Fin.ext hd
  have hf :
      (⟨(matrixCell row col).val % 2 ^ q, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ q)) = col :=
    Fin.ext hm
  rw [tensorWordOperands, he, hf, productSchedule_eval]

private theorem signTensorWordRoute_pack {q right : ℕ} (h : 0 < right) (h' : right ≤ 2 ^ q)
    (A B : MatrixWord q) :
    let P := productSchedule q
    (fun i : Fin (P.replicate (2 ^ q * 2 ^ q)).literalCount =>
      (signTensorWordRoute q right i.val).eval
        ((signTensorWordSource q).contents (carryInputs (matrixWordBits A) (matrixWordBits B)) 0)) =
      P.packBlocks (tensorWordOperands h h' A B) := by
  intro P
  funext wire
  obtain ⟨cell, bit, hw⟩ := exists_block_address wire
  simp only [LayerSchedule.packBlocks, hw, block_address_div cell bit, block_address_mod cell bit]
  change (signTensorWordRoute q right (cell.val * P.width + bit.val)).eval _ =
    (if hb : bit.val < P.literalCount then tensorWordOperands h h' A B cell ⟨bit.val,
      hb⟩ else false)
  have hd : (cell.val * P.width + bit.val) / (productSchedule q).width = cell.val :=
    block_address_div cell bit
  have hm : (cell.val * P.width + bit.val) % (productSchedule q).width = bit.val :=
    block_address_mod cell bit
  rw [signTensorWordRoute, hd, hm]
  let r : Fin (2 ^ q) := ⟨cell.val / 2 ^ q, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    cell.isLt⟩
  let c : Fin (2 ^ q) := ⟨cell.val % 2 ^ q, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  by_cases hb : bit.val < 2 ^ q
  · rw [ite_eq_left hb, dite_eq_left (show bit.val < P.literalCount from
      hb.trans_le (Nat.le_mul_of_pos_left _ (by decide))), AddressedGate.eval]
    let t : Fin (2 ^ q) := ⟨bit.val, hb⟩
    change (signTensorWordSource q).contents _ 0 (matrixTerm (tensorWordDiv r right)
      (tensorWordDiv c right) t).val = _
    rw [tensorWordSource_left, matrixWordBits_term]
    simp only [tensorWordOperands, carryInputs, dite_eq_left hb]
    rfl
  · rw [ite_eq_right hb]
    by_cases hf : bit.val < 2 * 2 ^ q
    · rw [ite_eq_left hf, dite_eq_left (show bit.val < P.literalCount from hf), AddressedGate.eval]
      let t : Fin (2 ^ q) := ⟨bit.val - 2 ^ q, by omega⟩
      change (signTensorWordSource q).contents _ 0
        (matrixBitWidth q + (matrixTerm (tensorWordMod r h h') (tensorWordMod c h h') t).val) = _
      rw [tensorWordSource_right, matrixWordBits_term]
      simp only [tensorWordOperands, carryInputs, dite_eq_right hb]
      rfl
    · rw [ite_eq_right hf, dite_eq_right (show ¬ bit.val < P.literalCount from hf),
      AddressedGate.eval]

/-- The result multiplies the child entries at each tensor address and gives identity padding
elsewhere. -/
theorem signTensorWordMatrix_eval {q left right : ℕ} (h : 0 < right) (h' : right ≤ 2 ^ q)
    (A B : MatrixWord q) (row col bit : Fin (2 ^ q)) :
    (signTensorWordMatrix q left right).circuit.eval (carryInputs (matrixWordBits A)
      (matrixWordBits B))
      (matrixTerm row col bit) =
    modularBit (if row.val < left * right ∧ col.val < left * right then
      A (tensorWordDiv row right) (tensorWordDiv col right) * B (tensorWordMod row h h')
        (tensorWordMod col h h')
      else if row = col then 1 else 0) bit := by
  let P := productSchedule q
  let cell := matrixCell row col
  have hd : (matrixTerm row col bit).val / 2 ^ q = cell.val := block_address_div cell bit
  have hm : (matrixTerm row col bit).val % 2 ^ q = bit.val := block_address_mod cell bit
  have hr : cell.val / 2 ^ q = row.val := block_address_div row col
  have hc : cell.val % 2 ^ q = col.val := block_address_mod row col
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents,
    signTensorWordCollect, hd, hm, hr, hc]
  by_cases hcap : row.val < left * right ∧ col.val < left * right
  · rw [ite_eq_left hcap, ite_eq_left hcap, AddressedGate.eval, LayerSchedule.routeInto_contents,
      signTensorWordRoute_pack h h' A B]
    let b : Fin P.width := bit.castLE P.resultCount_le
    change (P.replicate (2 ^ q * 2 ^ q)).contents (P.packBlocks (tensorWordOperands h h' A B))
      P.depth (cell.val * P.width + b.val) = _
    rw [P.replicate_contents _ P.depth cell b]
    change P.contents _ P.depth bit.val = _
    rw [← P.eval_eq_contents _ bit, tensorWordOperands_eval]
  · rw [ite_eq_right hcap, ite_eq_right hcap, AddressedGate.eval]
    by_cases he : row = col
    · simp only [he, ite_true, true_and, modularBit_one]
    · have hn : row.val ≠ col.val := fun hh => he (Fin.ext hh)
      simp only [ite_eq_right he, modularBit, ZMod.val_zero, Nat.zero_testBit, hn, false_and,
        decide_false]

private theorem integerMatrixWord_entry {q n : ℕ} (h : n ≤ 2 ^ q)
    (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    integerMatrixWord h A (i.castLE h) (j.castLE h) = (A i j : ZMod (2 ^ (2 ^ q))) := by
  simp only [integerMatrixWord, Matrix.map_apply, PolynomialSystems.MatrixPadding.identityPad,
    Fin.val_castLE, i.isLt, j.isLt,
    dite_true, Int.coe_castRingHom]

/-- The physical matrix bank delivers the signed integer tensor matrix in the determinant frame. -/
theorem signTensorWordMatrix_integer {q m n left right : ℕ}
    (hm : m ≤ left) (hn : n ≤ right) (hl : left ≤ 2 ^ q) (hr : right ≤ 2 ^ q)
    (hpos : 0 < right) (hcap : left * right ≤ 2 ^ q)
    (A : Matrix (Fin m) (Fin m) ℤ) (B : Matrix (Fin n) (Fin n) ℤ)
    (bit : Fin (matrixBitWidth q)) :
    (signTensorWordMatrix q left right).circuit.eval (carryInputs
      (matrixWordBits (integerMatrixWord hl (PolynomialSystems.MatrixPadding.identityPad hm A)))
      (matrixWordBits (integerMatrixWord hr (PolynomialSystems.MatrixPadding.identityPad hn
        B)))) bit =
    matrixWordBits (integerMatrixWord hcap (signTensorQueryMatrix hm hn A B)) bit := by
  obtain ⟨i, j, b, rfl⟩ := exists_matrixTerm bit
  rw [signTensorWordMatrix_eval hpos hr, matrixWordBits_term]
  by_cases hi : i.val < left * right <;> by_cases hj : j.val < left * right
  · rw [ite_eq_left ⟨hi, hj⟩]
    let u : Fin (left * right) := ⟨i.val, hi⟩
    let v : Fin (left * right) := ⟨j.val, hj⟩
    let u' := signTensorPair u
    let v' := signTensorPair v
    have hu : u.castLE hcap = i := Fin.ext rfl
    have hv : v.castLE hcap = j := Fin.ext rfl
    rw [← hu, ← hv, integerMatrixWord_entry]
    change modularBit (integerMatrixWord hl (PolynomialSystems.MatrixPadding.identityPad hm A)
      (u'.1.castLE hl) (v'.1.castLE hl) *
      integerMatrixWord hr (PolynomialSystems.MatrixPadding.identityPad hn B) (u'.2.castLE hr)
        (v'.2.castLE hr)) b = _
    rw [integerMatrixWord_entry, integerMatrixWord_entry]
    simp only [signTensorQueryMatrix, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Int.cast_mul]
    rfl
  · have he : i ≠ j := fun h => hj (h ▸ hi)
    simp only [hi, hj, he, integerMatrixWord, Matrix.map_apply,
      PolynomialSystems.MatrixPadding.identityPad, dite_true,
      dite_false, true_and, ite_false, map_zero]
  · have he : i ≠ j := fun h => hi (h.symm ▸ hj)
    simp only [hi, hj, he, integerMatrixWord, Matrix.map_apply,
      PolynomialSystems.MatrixPadding.identityPad, dite_true,
      dite_false, false_and, ite_true, ite_false, map_zero]
  · simp only [hi, hj, integerMatrixWord, Matrix.map_apply,
    PolynomialSystems.MatrixPadding.identityPad, dite_false, false_and,
      ite_false]
    split <;> simp

end RelativizedClasses
