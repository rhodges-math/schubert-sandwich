import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Product.Size
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Product.Sum
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Balanced.WordOperations

/-! # Contiguous operands and result prefixes for matrix product banks -/

namespace RelativizedClasses

/-- The bit width of a matrix of modular words. -/
abbrev matrixBitWidth (q : ℕ) : ℕ := (2 ^ q * 2 ^ q) * 2 ^ q

/-- Row-major bit encoding with each entry's bits kept together. -/
def matrixWordBits {q : ℕ} (A : MatrixWord q) (i : Fin (matrixBitWidth q)) : Bool :=
  let n := 2 ^ q
  have hn : 0 < n := Nat.two_pow_pos _
  let c := i.val / n
  have hc : c < n * n := (Nat.div_lt_iff_lt_mul hn).mpr i.isLt
  modularBit (A ⟨c / n, (Nat.div_lt_iff_lt_mul hn).mpr hc⟩ ⟨c % n, Nat.mod_lt _ hn⟩)
    ⟨i.val % n, Nat.mod_lt _ hn⟩

/-- The packed bit at a matrix term address is the corresponding bit of that matrix entry. -/
theorem matrixWordBits_term {q : ℕ} (A : MatrixWord q) (i j k : Fin (2 ^ q)) :
    matrixWordBits A (matrixTerm i j k) = modularBit (A i j) k := by
  have hd : (matrixTerm i j k).val / 2 ^ q = (matrixCell i j).val := block_address_div
    (matrixCell i j) k
  have hm : (matrixTerm i j k).val % 2 ^ q = k.val := block_address_mod (matrixCell i j) k
  have hi : (matrixCell i j).val / 2 ^ q = i.val := block_address_div i j
  have hj : (matrixCell i j).val % 2 ^ q = j.val := block_address_mod i j
  simp only [matrixWordBits, hd, hm, hi, hj]

private def flatMatrixInterleave (q wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  let c := wire / (2 * n)
  let i := wire % (2 * n)
  if i < n then .copy (c * n + i)
  else .copy (matrixBitWidth q + (c * n + (i - n)))

private def flatMatrixCollect (q wire : ℕ) : AddressedGate :=
  .copy ((wire / 2 ^ q) * (wordSumSchedule q).width + wire % 2 ^ q)

/-- Run matrix multiplication on two contiguous matrices, returning the product
in one contiguous prefix. -/
abbrev flatMatrixProduct (q : ℕ) : LayerSchedule :=
  ((bitSource (2 * matrixBitWidth q)).routeInto (matrixProductSchedule q) (flatMatrixInterleave
    q)).routeInto
    (bitSource (matrixBitWidth q)) (flatMatrixCollect q)

private theorem flatMatrixInterleave_correct {q : ℕ} (A B : MatrixWord q) :
    (fun i : Fin (matrixProductSchedule q).literalCount =>
      (flatMatrixInterleave q i.val).eval ((bitSource (2 * matrixBitWidth q)).contents
        (carryInputs (matrixWordBits A) (matrixWordBits B)) 0)) = matrixProductInputs A B := by
  funext wire
  obtain ⟨c, s, hs⟩ := exists_block_address wire
  obtain ⟨i, j, rfl⟩ := exists_matrixCell c
  have hd := block_address_div (matrixCell i j) s
  have hm := block_address_mod (matrixCell i j) s
  have hRead := matrixProductSource_read A B i j s
  rw [← hs, bitSource_contents (i := wire)] at hRead
  rw [hRead, hs, flatMatrixInterleave, hd, hm]
  by_cases h : s.val < 2 ^ q
  · let a := matrixTerm i j ⟨s.val, h⟩
    have hFit : a.val < 2 * matrixBitWidth q :=
      (show a.val < matrixBitWidth q from a.isLt).trans_le (by omega)
    rw [ite_eq_left h, AddressedGate.eval]
    change (bitSource (2 * matrixBitWidth q)).contents _ 0 a.val = _
    rw [bitSource_contents (i := ⟨a.val, hFit⟩)]
    simp only [carryInputs, dite_eq_left h, dite_eq_left a.isLt]
    exact matrixWordBits_term A i j ⟨s.val, h⟩
  · have h₂ : s.val - 2 ^ q < 2 ^ q := by have H := s.isLt; omega
    let b := matrixTerm i j ⟨s.val - 2 ^ q, h₂⟩
    have hFit : matrixBitWidth q + b.val < 2 * matrixBitWidth q := by
      have H : b.val < matrixBitWidth q := b.isLt
      omega
    have hn : ¬ matrixBitWidth q + b.val < matrixBitWidth q := by omega
    rw [ite_eq_right h, AddressedGate.eval]
    change (bitSource (2 * matrixBitWidth q)).contents _ 0 (matrixBitWidth q + b.val) = _
    rw [bitSource_contents (i := ⟨_, hFit⟩)]
    simp only [carryInputs, dite_eq_right h, dite_eq_right hn, Nat.add_sub_cancel_left]
    exact matrixWordBits_term B i j ⟨s.val - 2 ^ q, h₂⟩

/-- The contiguous schedule returns the exact modular matrix product. -/
theorem flatMatrixProduct_eval {q : ℕ} (A B : MatrixWord q) (k : Fin (matrixBitWidth q)) :
    (flatMatrixProduct q).circuit.eval
      (binaryBitInputs (s := flatMatrixProduct q) rfl (matrixWordBits A) (matrixWordBits B)) k =
      matrixWordBits (A * B) k := by
  obtain ⟨i, j, t, rfl⟩ := exists_matrixTerm k
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents]
  change (flatMatrixCollect q (matrixTerm i j t).val).eval _ = _
  have hd : (matrixTerm i j t).val / 2 ^ q = (matrixCell i j).val := block_address_div
    (matrixCell i j) t
  have hm : (matrixTerm i j t).val % 2 ^ q = t.val := block_address_mod (matrixCell i j) t
  rw [flatMatrixCollect, hd, hm, AddressedGate.eval, LayerSchedule.routeInto_contents]
  let args := fun i : Fin (matrixProductSchedule q).literalCount =>
    (flatMatrixInterleave q i.val).eval ((bitSource (2 * matrixBitWidth q)).contents
      (carryInputs (matrixWordBits A) (matrixWordBits B)) 0)
  change (matrixProductSchedule q).contents args (matrixProductSchedule q).depth
    ((matrixCell i j).val * (wordSumSchedule q).width + t.val) = _
  rw [show args = matrixProductInputs A B from flatMatrixInterleave_correct A B,
    matrixProductSchedule_contents, matrixWordBits_term]

/-- Two routing layers surround the matrix product schedule. -/
theorem flatMatrixProduct_depth (q : ℕ) : (flatMatrixProduct q).depth = 5 + 2 * (q *
    (2 * q + 9)) := by
  change (0 + (1 + (matrixProductSchedule q).depth)) + (1 + 0) = _
  rw [matrixProductSchedule_depth]
  omega

/-- The contiguous source and destination fit within the existing power bound. -/
theorem flatMatrixProduct_width_le (q : ℕ) : (flatMatrixProduct q).width ≤ 2 ^ (6 * q + 4) := by
  have hw : 2 * matrixBitWidth q ≤ 2 ^ (6 * q + 4) := by
    change 2 ^ 1 * (2 ^ q * 2 ^ q * 2 ^ q) ≤ _
    simp only [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact max_le (max_le hw (matrixProductSchedule_width_le q))
    ((show matrixBitWidth q ≤ 2 * matrixBitWidth q by omega).trans hw)

end RelativizedClasses
