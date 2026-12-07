import SchubertSandwich.Permanents.Permanent
import SchubertSandwich.Encodings.BitstringLists

/-! # Fixed-width nonnegative matrix entries

A unary dimension and unary width precede a row-major array of unsigned binary words.
The least significant digit comes first in each word. All readers are total on bitstrings.
-/

namespace Permanents

open Complexity Encodings LinearProgramming

/-- Frame an unsigned matrix payload with its unary dimension and word width. -/
def packWeightedWords (n W : ℕ) (body : List Bool) : List Bool :=
  pair (List.replicate n true) (pair (List.replicate W true) body)

/-- Encode a natural matrix using one common unsigned bit width. -/
def weightedMatrixCode (n W : ℕ) (A : Matrix (Fin n) (Fin n) ℕ) : List Bool :=
  packWeightedWords n W
    (vecStr W (fun k => if h : k < n * n then
      let ij := finProdFinEquiv.symm (⟨k, h⟩ : Fin (n * n))
      (A ij.1 ij.2 : ℤ) else 0) (n * n))

/-- The first unary field specifies the matrix order. -/
def weightedOrder (code : List Bool) : ℕ := (pairFst code).length

/-- The second unary field specifies the common unsigned entry width. -/
def weightedWidth (code : List Bool) : ℕ := (pairFst (pairSnd code)).length

/-- The remaining payload contains the row-major entry words. -/
def weightedBody (code : List Bool) : List Bool := pairSnd (pairSnd code)

/-- Read an unsigned entry word, padding missing bits by false. -/
def weightedWordAt (code : List Bool) (i j : ℕ) : List Bool :=
  blockOf (weightedWidth code) (weightedBody code) (i * weightedOrder code + j)

/-- Read a matrix entry as a nonnegative integer. -/
def weightedEntry (code : List Bool) (i j : ℕ) : ℕ := binValLE (weightedWordAt code i j)

/-- Unary metadata and a polynomial-time payload give a polynomial-time matrix code. -/
theorem packWeightedWords_mem_FP {N W : List Bool → ℕ} {B : List Bool → List Bool}
    (hN : UnaryFn N) (hW : UnaryFn W) (hB : B ∈ FP) :
    (fun z => packWeightedWords (N z) (W z) (B z)) ∈ FP :=
  mem_FP_pair (hN.replicate_mem_FP true) (mem_FP_pair (hW.replicate_mem_FP true) hB)

/-- The unary matrix order can be computed in polynomial time. -/
theorem weightedOrder_unary : UnaryFn weightedOrder := UnaryFn.length pairFst_mem_FP

/-- The unary common width can be computed in polynomial time. -/
theorem weightedWidth_unary : UnaryFn weightedWidth :=
  UnaryFn.length (mem_FP_comp pairSnd_mem_FP pairFst_mem_FP)

/-- Extracting the entry payload is a polynomial-time string operation. -/
theorem weightedBody_mem_FP : weightedBody ∈ FP :=
  mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP

/-- A polynomial-time pair of indices selects an entry word in polynomial time. -/
theorem weightedWordAt_mem_FP {Z : List Bool → List Bool} {I J : List Bool → ℕ}
    (hZ : Z ∈ FP) (hI : UnaryFn I) (hJ : UnaryFn J) :
    (fun z => weightedWordAt (Z z) (I z) (J z)) ∈ FP := by
  have hbody : (fun z => weightedBody (Z z)) ∈ FP :=
    mem_FP_comp (f := Z) (g := weightedBody) hZ weightedBody_mem_FP
  exact blockOf_mem_FP (weightedWidth_unary.comp hZ) hbody
    ((hI.mul (weightedOrder_unary.comp hZ)).add hJ)

/-- Any selected digit of an entry word can be read in polynomial time. -/
theorem weightedBit_mem_FP {Z : List Bool → List Bool} {I J K : List Bool → ℕ}
    (hZ : Z ∈ FP) (hI : UnaryFn I) (hJ : UnaryFn J) (hK : UnaryFn K) :
    (fun z => [((weightedWordAt (Z z) (I z) (J z))[K z]?).getD false]) ∈ FP :=
  getBit_mem_FP (weightedWordAt_mem_FP hZ hI hJ) hK

end Permanents
