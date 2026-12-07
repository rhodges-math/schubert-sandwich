import SchubertSandwich.Permanents.Permanent
import SchubertSandwich.Encodings.PositiveIntegers
import Mathlib.Logic.Equiv.Fin.Basic

/-! # The binary input for the zero-one permanent

The dimension is a unary run followed by a false delimiter. The square array is in
row-major order. The one-bit code containing only the delimiter is the empty matrix.
-/

noncomputable section

namespace Permanents

open Complexity Encodings
open scoped Classical

/-- A unary dimension followed by the delimiter and row-major entry bits. -/
def packMatrixBits (n : ℕ) (bits : List Bool) : List Bool :=
  List.replicate n true ++ false :: bits

/-- Encode a square Boolean matrix in row-major order. -/
def matrixCode {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) : List Bool :=
  packMatrixBits n (List.ofFn fun k : Fin (n * n) =>
    let ij := finProdFinEquiv.symm k
    A ij.1 ij.2)

/-- The number of true bits before the delimiter is the decoded dimension. -/
def matrixOrder (code : List Bool) : ℕ := positivePrefixLength code

/-- The delimiter and all square entry bits account for the complete input. -/
def MatrixCodeValid (code : List Bool) : Prop :=
  code.length = matrixOrder code + 1 + matrixOrder code * matrixOrder code

/-- Read a row-major matrix entry, returning false beyond the stored bits. -/
def matrixBit (code : List Bool) (i j : ℕ) : Bool :=
  ((code.drop (matrixOrder code + 1))[i * matrixOrder code + j]?).getD false

/-- Read the entries on the indicated square index set. -/
def matrixEntries (code : List Bool) (n : ℕ) : Matrix (Fin n) (Fin n) Bool :=
  fun i j => matrixBit code i.val j.val

/-- The zero-one permanent as a total bitstring function. -/
def perm01 (code : List Bool) : ℕ :=
  if MatrixCodeValid code then permanent01 (matrixEntries code (matrixOrder code)) else 0

/-- Writing a sized row-major array uses polynomial-time string operations. -/
theorem packMatrixBits_mem_FP {N : List Bool → ℕ} {B : List Bool → List Bool}
    (hN : UnaryFn N) (hB : B ∈ FP) : (fun z => packMatrixBits (N z) (B z)) ∈ FP :=
  Cobham.appendFn_mem_FP (hN.replicate_mem_FP true)
    (mem_FP_comp hB (Cobham.cons_mem_FP false))

/-- The input dimension is computable in unary in polynomial time. -/
theorem matrixOrder_unary : UnaryFn matrixOrder := UnaryFn.leadingTrueLength id_mem_FP

/-- Exact square-array length is a polynomial-time validity test. -/
theorem matrixCodeValid_fpPred : FPPred MatrixCodeValid :=
  FPPred.eq (UnaryFn.length id_mem_FP)
    ((matrixOrder_unary.add (UnaryFn.const 1)).add (matrixOrder_unary.mul matrixOrder_unary))

/-- Any effective row and column select an input bit in polynomial time. -/
theorem matrixBit_mem_FP {Z : List Bool → List Bool} {I J : List Bool → ℕ}
    (hZ : Z ∈ FP) (hI : UnaryFn I) (hJ : UnaryFn J) :
    (fun x => [matrixBit (Z x) (I x) (J x)]) ∈ FP := by
  have hN := matrixOrder_unary.comp hZ
  exact getBit_mem_FP (drop_mem_FP hZ (hN.add (UnaryFn.const 1))) ((hI.mul hN).add hJ)

/-- The dimension delimiter is recognized before the encoded matrix entries. -/
theorem matrixOrder_matrixCode {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) :
    matrixOrder (matrixCode A) = n := positivePrefixLength_header n _

/-- A canonically written square array passes the length test. -/
theorem matrixCode_valid {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) :
    MatrixCodeValid (matrixCode A) := by
  unfold MatrixCodeValid
  rw [matrixOrder_matrixCode]
  simp only [matrixCode, packMatrixBits, List.length_append, List.length_replicate,
    List.length_cons, List.length_ofFn, Nat.add_assoc, Nat.add_comm 1]

/-- Reading a canonically encoded matrix recovers each original entry. -/
theorem matrixEntries_matrixCode {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) :
    matrixEntries (matrixCode A) n = A := by
  funext i j
  let cells : List Bool := List.ofFn fun k : Fin (n * n) =>
    let ij := finProdFinEquiv.symm k
    A ij.1 ij.2
  let header : List Bool := List.replicate n true ++ [false]
  have hheader : header.length = n + 1 := by simp [header]
  have hcode : matrixCode A = header ++ cells := by
    simp only [matrixCode, packMatrixBits, header, cells, List.append_assoc, List.singleton_append]
  have hdrop : (matrixCode A).drop (n + 1) = cells := by
    rw [hcode]
    exact List.drop_left' hheader
  let k : Fin (n * n) := finProdFinEquiv (i, j)
  have hk : k.val = i.val * n + j.val := by
    change j.val + n * i.val = _
    ac_rfl
  have hlen : cells.length = n * n := List.length_ofFn
  have hi : k.val < cells.length := hlen.symm ▸ k.isLt
  change matrixBit (matrixCode A) i.val j.val = A i j
  unfold matrixBit
  rw [matrixOrder_matrixCode, hdrop, ← hk, List.getElem?_eq_getElem hi,
    Option.getD_some]
  dsimp only [cells]
  rw [List.getElem_ofFn]
  change A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 = A i j
  simp only [k, Equiv.symm_apply_apply]

/-- The bitstring function agrees with the mathematical permanent on every square input. -/
theorem perm01_matrixCode {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) :
    perm01 (matrixCode A) = permanent01 A := by
  unfold perm01
  rw [ite_eq_left (matrixCode_valid A), matrixOrder_matrixCode, matrixEntries_matrixCode]

/-- Malformed strings have zero permanent. -/
theorem perm01_of_invalid {code : List Bool} (h : ¬MatrixCodeValid code) : perm01 code = 0 := by
  unfold perm01
  rw [ite_eq_right h]

end Permanents
