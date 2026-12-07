import SchubertSandwich.Paper.ConditionalDecoder.QELiteralAddressWords
import Complexitylib.Classes.P.Iterate
import SchubertSandwich.PolynomialSystems.DecoderEncoding.BinaryWidth

/-! # Write the bounded-degree shape strides as binary numerals -/

namespace RelativizedClasses

open Complexity Function

private def tripleBinary (word : List Bool) : List Bool :=
  (3 * Nat.fromBitsLE word).bits

private theorem tripleBinary_mem_FP : tripleBinary ∈ FP :=
  binaryAddressMul_mem_FP (constFn_mem_FP (3 : ℕ).bits) id_mem_FP

private theorem tripleBinary_length (word : List Bool) :
    (tripleBinary word).length ≤ word.length + 2 := by
  rw [tripleBinary, Nat.size_eq_bits_len]
  apply Nat.size_le.mpr
  rw [pow_add]
  have h := Nat.fromBitsLE_lt_pow_length word
  omega

/-- A unary number of multiplications by three can write its binary power. -/
theorem unaryPowThree_bits_mem_FP {Count : List Bool → ℕ} (hc : UnaryFn Count) :
    (fun x => ((3 : ℕ) ^ Count x).bits) ∈ FP := by
  have iterate (n : ℕ) : tripleBinary^[n] (1 : ℕ).bits = ((3 : ℕ) ^ n).bits := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, tripleBinary, Nat.fromBitsLE_bits,
        pow_succ, Nat.mul_comm 3]
  refine mem_FP_of_eq (iterate_mem_FP_of_step_le tripleBinary_mem_FP (constFn_mem_FP (1 : ℕ).bits)
    hc.mem_FP 2 (fun _ i _ => by
      rw [Function.iterate_succ_apply']
      exact tripleBinary_length _)) fun x => ?_
  simpa only [Function.comp_apply, List.length_replicate] using iterate (Count x)

end RelativizedClasses

namespace PolynomialSystems

open Complexity RelativizedClasses

/-- For a degree-two query, the only exponential stride is a power of three with a short exponent.
Both literal length and all strides are written in binary. -/
theorem qeDegreeTwoStrides_mem_FP {Shape : List Bool → RealQEShape}
    (hdeg : ∀ x, (Shape x).degreeBound = 2)
    (hv : UnaryFn (fun x => quantifiedVariableCount (Shape x).blocks + 1))
    (ha : UnaryFn (fun x => (Shape x).atomCount))
    (hf : UnaryFn (fun x => (Shape x).formulaSize))
    (hw : (fun x => (Shape x).coefficientWidth.bits) ∈ FP) :
    ((fun x => (Shape x).denseLength.bits) ∈ FP) ∧
      ((fun x => (Shape x).literalLength.bits) ∈ FP) ∧
      ((fun x => (Shape x).atomStride.bits) ∈ FP) ∧
      ((fun x => (Shape x).coefficientStride.bits) ∈ FP) ∧
      ((fun x => (Shape x).nodeStride.bits) ∈ FP) := by
  have hcoeff : (fun x => (Shape x).coefficientStride.bits) ∈ FP := by
    refine mem_FP_of_eq (binaryAddressAdd_mem_FP hw (constFn_mem_FP (1 : ℕ).bits)) fun x => ?_
    simp only [RealQEShape.coefficientStride, Nat.fromBitsLE_bits]
  have hcount : (fun x => (Shape x).coefficientCount.bits) ∈ FP := by
    refine mem_FP_of_eq (unaryPowThree_bits_mem_FP hv) fun x => ?_
    simp only [RealQEShape.coefficientCount, hdeg, Nat.reduceAdd]
  have hatom : (fun x => (Shape x).atomStride.bits) ∈ FP := by
    refine mem_FP_of_eq (binaryAddressAdd_mem_FP (constFn_mem_FP (3 : ℕ).bits)
      (binaryAddressMul_mem_FP hcount hcoeff)) fun x => ?_
    simp only [RealQEShape.atomStride, Nat.fromBitsLE_bits]
  have hdense : (fun x => (Shape x).denseLength.bits) ∈ FP := by
    refine mem_FP_of_eq (binaryAddressMul_mem_FP (bits_mem_FP ha) hatom) fun x => ?_
    simp only [RealQEShape.denseLength, Nat.fromBitsLE_bits]
  have hnodeWidth : UnaryFn (fun x => (Shape x).nodeStride) := by
    refine ((UnaryFn.const 3).add ((UnaryFn.const 1).max ha.size)).of_eq (fun x => ?_)
    rw [RealQEShape.nodeStride, qeBinaryWidth_eq]
  have hnode := bits_mem_FP hnodeWidth
  have htotal : (fun x => (Shape x).literalLength.bits) ∈ FP := by
    refine mem_FP_of_eq (binaryAddressAdd_mem_FP hdense
      (binaryAddressMul_mem_FP (bits_mem_FP hf) hnode)) fun x => ?_
    simp only [RealQEShape.literalLength, Nat.fromBitsLE_bits]
  exact ⟨hdense, htotal, hatom, hcoeff, hnode⟩

end PolynomialSystems

