import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.MomentOperand
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Layout.CarriedRegisters

/-! # Computing every Berkowitz moment in disjoint register banks -/

namespace PolynomialSystems.Berkowitz

open RelativizedClasses

/-- The moment at one principal pivot and exponent uses a balanced tree of padded matrix factors. -/
abbrev momentGridBank (q : ℕ) : LayerSchedule := matrixProductBank q (q + 1)

/-- Run one moment product for each pair of padded pivot and exponent addresses. -/
abbrev momentGridCore (q : ℕ) : LayerSchedule := (momentGridBank q).replicate (2 ^ q * 2 ^ q)

/-- The high address chooses a principal row and exponent, and the low
address chooses one factor and bit of the corresponding product. -/
def momentGridRoute (q n wire : ℕ) : AddressedGate :=
  let N := 2 ^ q
  let P := (flatMatrixProduct q).width
  let V := (momentGridBank q).width
  let cell := wire / V
  let localWire := wire % V
  let r := cell / N
  if r < n then indexedMomentOperandGate q n r (cell % N) (localWire / P) (localWire % P)
  else .constant false

private def momentGridProductBits {q n : ℕ} (A : MatrixWord q) (hn : n ≤ 2 ^ q)
    (cell : Fin (2 ^ q * 2 ^ q)) : Fin (momentGridBank q).literalCount → Bool :=
  if h : cell.val / 2 ^ q < n then
    matrixProductBankInputs (indexedMomentFactors A hn ⟨cell.val / 2 ^ q, h⟩ (cell.val % 2 ^ q))
  else fun _ => false

/-- The zero layer of the bank reads one element of the padded operand list. -/
theorem matrixProductBankInput_at_zero {q t : ℕ} (F : ℕ → MatrixWord q)
    (w : Fin (matrixProductBank q t).width) :
    let P := flatMatrixProduct q
    P.contents (binaryBitInputs (s := P) rfl (matrixWordBits (F (w.val / P.width)))
      (matrixWordBits (1 : MatrixWord q))) 0 (w.val % P.width) =
    (matrixProductBank q t).contents (matrixProductBankInputs F) 0 w.val := by
  dsimp only
  obtain ⟨i, j, he⟩ := exists_block_address w
  rw [he, block_address_div i j, block_address_mod i j]
  exact (LayerSchedule.replicate_contents (flatMatrixProduct q)
    (fun b => binaryBitInputs (s := flatMatrixProduct q) rfl (matrixWordBits (F b.val))
      (matrixWordBits (1 : MatrixWord q))) 0 i j).symm

/-- Route all moment inputs and retain the original matrix for the linear terms. -/
abbrev berkowitzMomentGrid (q n : ℕ) : LayerSchedule :=
  (bitSource (matrixBitWidth q)).routeInto ((momentGridCore q).carryAlong (matrixBitWidth q))
    ((momentGridCore q).carryRoute (momentGridRoute q n) AddressedGate.copy)

private theorem momentGridRoute_packed {q n : ℕ} (A : MatrixWord q) (hn : n ≤ 2 ^ q) :
    (fun i : Fin (momentGridCore q).literalCount => (momentGridRoute q n i.val).eval
      ((bitSource (matrixBitWidth q)).contents (matrixWordBits A) 0)) =
      (momentGridBank q).packBlocks (momentGridProductBits A hn) := by
  funext wire
  obtain ⟨cell, localWire, haddr⟩ := exists_block_address wire
  have hWidth : (momentGridBank q).literalCount = (momentGridBank q).width := rfl
  have hWire : wire = ⟨cell.val * (momentGridBank q).width + localWire.val,
      block_address_lt cell localWire⟩ := Fin.ext haddr
  rw [hWire]
  simp only [momentGridRoute, LayerSchedule.packBlocks, block_address_div, block_address_mod]
  have hlit : localWire.val < (momentGridBank q).literalCount := hWidth.symm ▸ localWire.isLt
  rw [dite_eq_left hlit]
  by_cases h : cell.val / 2 ^ q < n
  · let r : Fin n := ⟨cell.val / 2 ^ q, h⟩
    let k := cell.val % 2 ^ q
    let F := indexedMomentFactors A hn r k
    rw [ite_eq_left r.isLt, indexedMomentOperandGate_eval A hn r k]
    rw [momentGridProductBits, dite_eq_left r.isLt]
    have he := matrixProductBankInput_at_zero F localWire
    dsimp only at he
    conv_rhs at he => rw [LayerSchedule.contents, dite_eq_left hlit]
    exact he
  · rw [ite_eq_right h, AddressedGate.eval]
    rw [momentGridProductBits, dite_eq_right h]

private theorem momentGrid_terminal {q n : ℕ} (A : MatrixWord q) (hn : n ≤ 2 ^ q) :
    (berkowitzMomentGrid q n).contents (matrixWordBits A) (berkowitzMomentGrid q n).depth =
      ((momentGridCore q).carryAlong (matrixBitWidth q)).contents
        ((momentGridCore q).carryInputs ((momentGridBank q).packBlocks (momentGridProductBits A hn))
          (matrixWordBits A))
        (momentGridCore q).depth := by
  rw [LayerSchedule.routeCarryAlong_contents, momentGridRoute_packed]
  have h : (fun i : Fin (matrixBitWidth q) => (AddressedGate.copy i.val).eval
      ((bitSource (matrixBitWidth q)).contents (matrixWordBits A) 0)) = matrixWordBits A :=
    funext (bitSource_contents (matrixWordBits A))
  rw [h]

/-- Each bank exposes the bits of the corresponding principal-tail moment. -/
theorem momentGrid_contents {q n : ℕ} (A : MatrixWord q) (hn : n ≤ 2 ^ q) (r : Fin n)
    (k bit : Fin (2 ^ q)) :
    (berkowitzMomentGrid q n).contents (matrixWordBits A) (berkowitzMomentGrid q n).depth
      ((matrixCell (Fin.castLE hn r) k).val * (momentGridBank q).width + bit.val) =
      modularBit (moment (indexedPrincipalRow A hn r) (indexedPrincipalColumn A hn r)
        (indexedPrincipalTail A hn r) k.val) bit := by
  rw [momentGrid_terminal A hn]
  let cell := matrixCell (Fin.castLE hn r) k
  have hi : bit.val < matrixBitWidth q := by
    simpa only [matrixTerm, matrixCell, Fin.val_zero, Nat.zero_mul, Nat.zero_add] using
      (matrixTerm (0 : Fin (2 ^ q)) 0 bit).isLt
  let j : Fin (momentGridBank q).width := ⟨bit.val, hi.trans_le (momentGridBank q).resultCount_le⟩
  have hwire := block_address_lt cell j
  rw [LayerSchedule.carryAlong_core _ _ _ hwire, LayerSchedule.replicate_contents _ _ _ cell j]
  have hd : cell.val / 2 ^ q = r.val := block_address_div (Fin.castLE hn r) k
  have hm : cell.val % 2 ^ q = k.val := block_address_mod (Fin.castLE hn r) k
  rw [momentGridProductBits, hd, hm, dite_eq_left r.isLt]
  have hk : k.val + 2 ≤ 2 ^ (q + 1) := by
    rw [pow_succ]
    have h := k.isLt
    have hN := Nat.two_pow_pos q
    omega
  have h := indexedMomentBank_eval A hn r k.val (q + 1) hk bit
  rw [LayerSchedule.eval_eq_contents] at h
  simpa only [matrixTerm, matrixCell, Fin.val_zero, Nat.zero_mul, Nat.zero_add] using h

/-- The extra registers preserve the initial matrix bits. -/
theorem momentGrid_retained {q n : ℕ} (A : MatrixWord q) (hn : n ≤ 2 ^ q) (i : Fin
    (matrixBitWidth q)) :
    (berkowitzMomentGrid q n).contents (matrixWordBits A) (berkowitzMomentGrid q n).depth
      ((momentGridCore q).width + i.val) = matrixWordBits A i := by
  rw [momentGrid_terminal A hn]
  exact LayerSchedule.carryAlong_retained _ _ _ le_rfl i

end PolynomialSystems.Berkowitz
