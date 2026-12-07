import SchubertSandwich.Paper.ConditionalDecoder.MatrixProductTerms
import SchubertSandwich.Paper.IntegerCoefficientFP

/-! # Read the two Hermitian outputs from their saved chart matrices -/

noncomputable section

namespace Sandwich

open Complexity CompactIncidence Encodings

/-- The Hermitian output reads the two transposed scalars in its selected matrix. -/
def chartHermitianTerm (n coordinates extended block i j : ℕ) (wires : List Bool) : List Bool :=
  let offset := block * (n * n * 2)
  let read := fun a b e => chartMatrixSavedScalar n coordinates offset a b e wires
  let result := if j ≤ i then chartBinaryWord extended .add (read i j true) (read j i true)
    else chartBinaryWord extended .sub (read i j false) (read j i false)
  chartBinaryWord extended .mul (chartLiteralWord (chartRationalWord (1 / 2))) result

/-- The output-coordinate template uses two saved scalars and three gates. -/
theorem chartHermitianTerm_mem_FP {N C E B I J : List Bool → ℕ} {W : List Bool → List Bool}
    (hn : UnaryFn N) (hc : UnaryFn C) (he : UnaryFn E) (hb : UnaryFn B) (hi : UnaryFn I)
      (hj : UnaryFn J)
    (hw : W ∈ FP) :
    (fun x => chartHermitianTerm (N x) (C x) (E x) (B x) (I x) (J x) (W x)) ∈ FP := by
  have off := hb.mul ((hn.mul hn).mul (UnaryFn.const 2))
  have coords := bits_mem_FP hc
  have ext := bits_mem_FP he
  have h₁ := fun b => chartMatrixSavedScalar_mem_FP hn off hi hj coords hw b
  have h₂ := fun b => chartMatrixSavedScalar_mem_FP hn off hj hi coords hw b
  have add := chartBinaryWord_mem_FP .add ext (h₁ true) (h₂ true)
  have sub := chartBinaryWord_mem_FP .sub ext (h₁ false) (h₂ false)
  have choice := FPPred.ite_mem_FP (FPPred.le hj hi) add sub
  have raw := chartBinaryWord_mem_FP .mul ext
    (constFn_mem_FP (chartLiteralWord (chartRationalWord (1 / 2)))) choice
  simpa only [chartHermitianTerm, Nat.fromBitsLE_bits] using raw

/-- Read the target matrix number and its two indices in polynomial time. -/
theorem chartTargetTerm_at_mem_FP {N C E : List Bool → ℕ} {W : List Bool → List Bool}
    (hn : UnaryFn N) (hc : UnaryFn C) (he : UnaryFn E) (hw : W ∈ FP) :
    (fun x =>
      let n := N (pairFst x)
      let k := (pairSnd x).length
      let a := hermitianCoordinateDecode n (k % (n * n))
      chartHermitianTerm n (C (pairFst x)) (E (pairFst x)) (k / (n * n)) a.1 a.2 (W (pairFst
        x))) ∈ FP := by
  have rank := hn.comp pairFst_mem_FP
  have k := UnaryFn.length pairSnd_mem_FP
  obtain ⟨row, col⟩ := (Sandwich.unaryFn_hermitianCoordinateDecode) rank (k.mod (rank.mul rank))
  exact chartHermitianTerm_mem_FP rank (hc.comp pairFst_mem_FP) (he.comp pairFst_mem_FP)
    (k.div (rank.mul rank)) row col (mem_FP_comp pairFst_mem_FP hw)

end Sandwich
