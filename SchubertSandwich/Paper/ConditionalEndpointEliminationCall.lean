import SchubertSandwich.Paper.ConditionalEndpointMachineShape
import SchubertSandwich.Paper.ConditionalEndpointOutputOrder
import SchubertSandwich.Paper.ConditionalDecoder.EndpointCoefficientReader
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.IndexedPhaseStart

/-! # Starting Renegar's indexed machine at one selected output position -/

noncomputable section

namespace Sandwich

open Complexity PolynomialSystems RelativizedClasses

/-- Start the elimination readout with the short header and its virtual input context. -/
def endpointQEPhase {k : ℕ} (machine : TM k) (b : Polynomial ℕ) (allow : List Bool → ℕ)
    (request : List Bool) : List Bool :=
  let context := pairFst request
  let source := pairFst context
  let shape := endpointMachineShape b source
  startIndexedPhase machine true false 0 shape.wire (Nat.fromBitsLE (pairSnd request))
    shape.literalLength (allow source) context

/-- The literal input length is written in binary and its workspace cap in unary. -/
theorem endpointQEPhase_mem_FP {k : ℕ} (machine : TM k) (b : Polynomial ℕ)
    {allow : List Bool → ℕ} (space : UnaryFn allow) : endpointQEPhase machine b allow ∈ FP := by
  let source := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  exact startIndexedPhase_mem_FP machine true false (Record := fun _ => 0)
    (Shape := fun x => (endpointMachineShape b (pairFst (pairFst x))).wire) (constFn_mem_FP [])
    (mem_FP_comp (g := fun x => (endpointMachineShape b x).wire) source
      (endpointMachineShape_wire_mem_FP b))
    (DirectoryNat.read pairSnd_mem_FP) ((endpointMachineShape_strides b).2.1.comp source)
    (space.comp source) pairFst_mem_FP

/-- The padded slot and binary widths suffice to redirect one coefficient request to Renegar. -/
def endpointCoefficientCall {k : ℕ} (machine : TM k) (b : Polynomial ℕ) (allow : List Bool → ℕ)
    (request : List Bool) : List Bool :=
  let metadata := pairFst request
  let context := pairFst metadata
  let fields := pairSnd metadata
  let factor := Nat.fromBitsLE (pairFst fields)
  let width := Nat.fromBitsLE (pairFst (pairSnd fields))
  let slot := Nat.fromBitsLE (pairSnd (pairSnd fields))
  let index := endpointCoefficientAddress factor width slot (Nat.fromBitsLE (pairSnd request))
  endpointQEPhase machine b allow (pair context index.bits)

/-- A dense coefficient address is computed without materializing the selected polynomial. -/
theorem endpointCoefficientCall_mem_FP {k : ℕ} (machine : TM k) (b : Polynomial ℕ)
    {allow : List Bool → ℕ} (space : UnaryFn allow) : endpointCoefficientCall machine b allow ∈ FP
      := by
  have context := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have fields := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have factor := mem_FP_comp fields pairFst_mem_FP
  have rest := mem_FP_comp fields pairSnd_mem_FP
  have width := mem_FP_comp rest pairFst_mem_FP
  have slot := mem_FP_comp rest pairSnd_mem_FP
  have addr := endpointCoefficientAddress_bits_mem_FP factor width slot pairSnd_mem_FP
  exact mem_FP_comp (g := endpointQEPhase machine b allow) (mem_FP_pair context addr)
    (endpointQEPhase_mem_FP machine b space)

/-- The degree search reads a magnitude bit, skipping the coefficient's sign bit. -/
def endpointDegreeCoefficientCall {k : ℕ} (machine : TM k) (b : Polynomial ℕ)
    (allow : List Bool → ℕ) (request : List Bool) : List Bool :=
  let metadata := pairFst request
  let fields := pairSnd metadata
  let factor := Nat.fromBitsLE (pairFst fields)
  let width := Nat.fromBitsLE (pairFst (pairSnd fields))
  let degree := Nat.fromBitsLE (pairFst (pairSnd request))
  let bit := Nat.fromBitsLE (pairSnd (pairSnd request))
  let index := degree * ((width + 1) * factor + 1) + (bit + 1)
  endpointCoefficientCall machine b allow (pair metadata index.bits)

/-- The degree step uses only compact addresses. -/
theorem endpointDegreeCoefficientCall_mem_FP {k : ℕ} (machine : TM k) (b : Polynomial ℕ)
    {allow : List Bool → ℕ} (space : UnaryFn allow) :
    endpointDegreeCoefficientCall machine b allow ∈ FP := by
  have fields := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  let factor := DirectoryNat.read (mem_FP_comp fields pairFst_mem_FP)
  let width := DirectoryNat.read (mem_FP_comp (mem_FP_comp fields pairSnd_mem_FP) pairFst_mem_FP)
  let degree := DirectoryNat.read (mem_FP_comp pairSnd_mem_FP pairFst_mem_FP)
  let bit := DirectoryNat.read (mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP)
  let one := DirectoryNat.constant 1
  let address := (degree.mul (((width.add one).mul factor).add one)).add (bit.add one)
  exact mem_FP_comp (g := endpointCoefficientCall machine b allow) (mem_FP_pair pairFst_mem_FP
    address)
    (endpointCoefficientCall_mem_FP machine b space)

end Sandwich
