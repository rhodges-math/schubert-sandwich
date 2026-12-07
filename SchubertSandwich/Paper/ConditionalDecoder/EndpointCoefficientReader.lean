import SchubertSandwich.Paper.ConditionalDecoder.EndpointCoefficientAddress
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.BinaryAddressDivision

/-! # The compact address of a coefficient in the polynomial selected by advice -/

namespace Sandwich

open Complexity PolynomialSystems RelativizedClasses

/-- Multiplication and quotient on short address fields locate a bit of the selected
univariate polynomial in the padded elimination output. -/
theorem endpointCoefficientAddress_bits_mem_FP {Factor Width PolynomialIndex Address : List
    Bool → List Bool}
    (hf : Factor ∈ FP) (hw : Width ∈ FP) (hp : PolynomialIndex ∈ FP) (ha : Address ∈ FP) :
    (fun z => (endpointCoefficientAddress (Nat.fromBitsLE (Factor z)) (Nat.fromBitsLE (Width z))
      (Nat.fromBitsLE (PolynomialIndex z)) (Nat.fromBitsLE (Address z))).bits) ∈ FP := by
  let one := constFn_mem_FP (Nat.bits 1)
  let four := constFn_mem_FP (Nat.bits 4)
  let five := constFn_mem_FP (Nat.bits 5)
  have hF := binaryAddressAdd_mem_FP hf one
  have hW := binaryAddressAdd_mem_FP hw one
  have hcoef := binaryAddressAdd_mem_FP (binaryAddressMul_mem_FP hW hf) one
  have hAtom := binaryAddressAdd_mem_FP (binaryAddressMul_mem_FP hF hcoef) four
  have hClause := binaryAddressAdd_mem_FP (binaryAddressMul_mem_FP hf hAtom) one
  have hRow := binaryAddressMul_mem_FP (binaryAddressDiv_mem_FP hp hf) hClause
  have hWithin := binaryAddressMul_mem_FP (binaryAddressMod_mem_FP hp hf) hAtom
  refine mem_FP_of_eq (binaryAddressAdd_mem_FP hRow
    (binaryAddressAdd_mem_FP hWithin (binaryAddressAdd_mem_FP five ha))) fun z => ?_
  simp only [endpointCoefficientAddress, qeOutputClauseStride, qeOutputAtomStride,
    Nat.fromBitsLE_bits]
  congr 1
  ring

end Sandwich
