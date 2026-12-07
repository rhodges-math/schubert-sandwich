import SchubertSandwich.Permanents.SignedPermanentModulus
import SchubertSandwich.Permanents.WeightedReduction
import SchubertSandwich.Encodings.NaturalBinaryOutput
import SchubertSandwich.Encodings.WordWidths

/-! # The polynomial-time query using residue weights

The unsigned input to the binary-weight graph writer consists of the low
digits of each signed entry at the selected modulus width.
-/

namespace Permanents

open Complexity Encodings LinearProgramming

/-- The modulus is a power of two with polynomially many bits. -/
theorem signedModulusExponent_unary : UnaryFn signedModulusExponent := by
  have hn := weightedOrder_unary
  exact ((hn.mul hn).add (weightedWidth_unary.mul hn)).add (UnaryFn.const 2)

private theorem entry_residue_wordFn {Z : List Bool → List Bool} {I J : List Bool → ℕ}
    (hZ : Z ∈ FP) (hI : UnaryFn I) (hJ : UnaryFn J) :
    WordFn (fun z => signedModulusExponent (Z z))
      (fun z => signedEntry (Z z) (I z) (J z)) := by
  let E : List Bool → ℕ := fun z => signedModulusExponent (Z z)
  let W : List Bool → ℕ := fun z => E z + weightedWidth (Z z)
  have hE : UnaryFn E := signedModulusExponent_unary.comp hZ
  have hW : UnaryFn W := hE.add (weightedWidth_unary.comp hZ)
  have hentry := signedEntry_wordFn hZ hW hI hJ (fun z => Nat.le_add_left _ (E z))
  exact hentry.narrow hE fun z => Nat.le_add_right _ _

/-- Pack the signed-entry residue words in row-major order. -/
def signedModulusWeightCode (code : List Bool) : List Bool :=
  let n := weightedOrder code
  let W := signedModulusExponent code
  packWeightedWords n W (vecStr W (fun i => signedEntry code (i / n) (i % n)) (n * n))

/-- The residue-weight matrix is written in polynomial time. -/
theorem signedModulusWeightCode_mem_FP : signedModulusWeightCode ∈ FP := by
  have hn := weightedOrder_unary
  have hN := hn.comp pairFst_mem_FP
  exact packWeightedWords_mem_FP hn signedModulusExponent_unary
    (vecStr_mem_FP (hn.mul hn)
      (entry_residue_wordFn pairFst_mem_FP (UnaryFn.idx.div hN) (UnaryFn.idx.mod hN)))

/-- The written unsigned matrix consists exactly of the typed residue entries. -/
theorem signedModulusWeightCode_eq (code : List Bool) :
    signedModulusWeightCode code = weightedMatrixCode (weightedOrder code)
      (signedModulusExponent code) (signedModulusEntries code) := by
  dsimp only [signedModulusWeightCode, weightedMatrixCode, vecStr]
  apply congrArg (packWeightedWords (weightedOrder code) (signedModulusExponent code))
  apply List.flatMap_congr
  intro i hi
  have hindex := List.mem_range.mp hi
  rw [dite_eq_left hindex]
  let ij := finProdFinEquiv.symm (⟨i, hindex⟩ :
    Fin (weightedOrder code * weightedOrder code))
  let E := signedModulusExponent code
  let a := signedEntry code ij.1.val ij.2.val
  change word E a = word E (residue E a : ℤ)
  apply eq_word_iff.mpr
  rw [binValLE_word]
  exact ⟨length_word _ _, Int.ModEq.refl _⟩

/-- The sole zero-one query replaces the binary residue weights by private vertices. -/
def signedModulusQuery (code : List Bool) : List Bool :=
  weightedToZeroOne (signedModulusWeightCode code)

/-- The signed permanent's one zero-one query is computable in polynomial time. -/
theorem signedModulusQuery_mem_FP : signedModulusQuery ∈ FP :=
  mem_FP_comp signedModulusWeightCode_mem_FP weightedToZeroOne_mem_FP

/-- Each query returns the exact unsigned residue-matrix permanent. -/
theorem signedModulusQuery_correct (code : List Bool) :
    perm01 (signedModulusQuery code) = Matrix.permanent (signedModulusEntries code) := by
  unfold signedModulusQuery
  rw [signedModulusWeightCode_eq]
  exact weightedToZeroOne_correct _ _ _ fun i j => residue_lt _ _

end Permanents
