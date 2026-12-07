import SchubertSandwich.PolynomialSystems.DecoderEncoding.QESyntaxWords
import SchubertSandwich.Paper.ConditionalDecoder.QEHeaderWords
import SchubertSandwich.Encodings.NaturalBits

/-! # Polynomial-time words for the fixed-size syntax records -/

namespace PolynomialSystems

open Complexity Encodings LinearProgramming

/-- A node has a fixed-width tag and an atom field sized by the number of atoms. -/
theorem qeNodeWord_mem_FP {A V : List Bool → ℕ} (ha : UnaryFn A) (hv : UnaryFn V) (tag : ℕ) :
    (fun z => qeNodeWord (A z) tag (V z)) ∈ FP := by
  have hw := ((UnaryFn.const 1).max (natSize_unary ha)).of_eq fun z => (qeBinaryWidth_eq (A z)).symm
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP (constFn_mem_FP (Nat.toBitsLE 3 tag))
    (toBitsLE_mem_FP hw hv)) fun z => ?_
  simp only [qeNodeWord, qeFixedBits_toBitsLE]

/-- A compact conjunction body writes two nodes per indexed atom. -/
def qeConjunctionWords (atoms n : ℕ) (atom : ℕ → ℕ) : List Bool :=
  (List.range n).flatMap (fun i => qeNodeWord atoms 4 0 ++ qeNodeWord atoms 2 (atom i)) ++
    qeNodeWord atoms 1 0

/-- The conjunction writer materializes only its polynomial number of nodes. -/
theorem qeConjunctionWords_mem_FP {A N : List Bool → ℕ} {atom : List Bool → ℕ → ℕ}
    (ha : UnaryFn A) (hn : UnaryFn N)
    (h : UnaryFn (fun z => atom (pairFst z) (pairSnd z).length)) :
    (fun z => qeConjunctionWords (A z) (N z) (atom z)) ∈ FP := by
  have hatom := ha.comp pairFst_mem_FP
  have hnode := Cobham.appendFn_mem_FP (qeNodeWord_mem_FP hatom (UnaryFn.const 0) 4)
    (qeNodeWord_mem_FP hatom h 2)
  exact Cobham.appendFn_mem_FP (flatMap_range_mem_FP' hn hnode)
    (qeNodeWord_mem_FP ha (UnaryFn.const 0) 1)

end PolynomialSystems
