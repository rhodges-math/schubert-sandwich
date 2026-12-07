import SchubertSandwich.Paper.ConditionalEndpointEliminationCall
import SchubertSandwich.Paper.ConditionalDecoder.TargetRootPhase

/-! # The binary header of one root read and its one-coefficient callback -/

noncomputable section

namespace Sandwich

open Complexity RelativizedClasses

/-- The virtual root reader forwards one coefficient address to the elimination phase. -/
def endpointRootLiteralCall {k : ℕ} (machine : TM k) (b : Polynomial ℕ)
    (qeSpace : List Bool → ℕ) (request : List Bool) : List Bool :=
  true :: endpointCoefficientCall machine b qeSpace request

/-- A root coefficient read only opens the next virtual tape. -/
theorem endpointRootLiteralCall_mem_FP {k : ℕ} (machine : TM k) (b : Polynomial ℕ)
    {qeSpace : List Bool → ℕ} (space : UnaryFn qeSpace) :
    endpointRootLiteralCall machine b qeSpace ∈ FP :=
  Cobham.appendFn_mem_FP (constFn_mem_FP [true]) (endpointCoefficientCall_mem_FP machine b space)

private abbrev rootCallMetadata (word : List Bool) : List Bool := pairFst word
private abbrev rootCallParameter (word : List Bool) : List Bool := pairSnd word
private abbrev rootCallCoefficient (word : List Bool) : List Bool := pairFst (rootCallMetadata word)
private abbrev rootCallPrecision (word : List Bool) : List Bool := pairFst (pairSnd
  (rootCallMetadata word))
private abbrev rootCallRoot (word : List Bool) : List Bool := pairSnd (pairSnd (rootCallMetadata
  word))
private abbrev rootCallDegree (word : List Bool) : List Bool := pairFst (rootCallParameter word)
private abbrev rootCallBit (word : List Bool) : List Bool := (pairSnd (rootCallParameter
  word)).drop 1
private abbrev rootCallMode (word : List Bool) : Bool := (pairSnd (rootCallParameter
  word))[0]?.getD false

private abbrev rootCallFactor (word : List Bool) : ℕ :=
  Nat.fromBitsLE (pairFst (pairSnd (rootCallCoefficient word)))

private abbrev rootCallInputWidth (word : List Bool) : ℕ :=
  Nat.fromBitsLE (pairFst (pairSnd (pairSnd (rootCallCoefficient word))))

private abbrev rootCallWidth (word : List Bool) : ℕ :=
  (rootCallInputWidth word + 1) * rootCallFactor word

/-- The root request publishes just the degree, coefficient width, precision, and index.
Its metadata keeps the Renegar header and padded polynomial location for subsequent reads. -/
def endpointRootCall {k : ℕ} (machine : TM k) (constant power : ℕ) (word : List Bool) : List Bool :=
  let degree := Nat.fromBitsLE (rootCallDegree word)
  let width := rootCallWidth word
  let precision := Nat.fromBitsLE (rootCallPrecision word)
  let index := Nat.fromBitsLE (rootCallRoot word)
  let mode := rootCallMode word
  let shape := mode :: pair (pair degree.bits (pair width.bits precision.bits)) index.bits
  let bit := if mode then Nat.fromBitsLE (rootCallBit word) else 2 * index * (width + precision + 6)
  startIndexedPhase machine false true 0 shape bit (rootBitLiteralLength degree width)
    (targetRootAllowance degree width precision constant power) (rootCallCoefficient word)

/-- The local phase allocates a polynomial unary allowance and keeps all large fields binary. -/
theorem endpointRootCall_mem_FP {k : ℕ} (machine : TM k) (constant power : ℕ) :
    endpointRootCall machine constant power ∈ FP := by
  have coeff : rootCallCoefficient ∈ FP := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have params := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have precision : rootCallPrecision ∈ FP := mem_FP_comp params pairFst_mem_FP
  have root : rootCallRoot ∈ FP := mem_FP_comp params pairSnd_mem_FP
  have degree : rootCallDegree ∈ FP := mem_FP_comp pairSnd_mem_FP pairFst_mem_FP
  have tail := mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP
  have bit : rootCallBit ∈ FP := drop_mem_FP tail (.const 1)
  let mode := FPPred.getBit tail (.const 0)
  have loc := mem_FP_comp coeff pairSnd_mem_FP
  let factor : DirectoryNat rootCallFactor := .read (mem_FP_comp loc pairFst_mem_FP)
  let inputWidth : DirectoryNat rootCallInputWidth :=
    .read (mem_FP_comp (mem_FP_comp loc pairSnd_mem_FP) pairFst_mem_FP)
  let width : DirectoryNat rootCallWidth := (inputWidth.add (.constant 1)).mul factor
  let p := DirectoryNat.read precision
  let d := DirectoryNat.read degree
  let j := DirectoryNat.read root
  let magnitude := DirectoryNat.read bit
  let sgn := ((DirectoryNat.constant 2).mul j).mul ((width.add p).add (.constant 6))
  let position := DirectoryNat.branch mode magnitude sgn
  have shape := Cobham.appendFn_mem_FP (FPPred.flag_mem_FP mode)
    (mem_FP_pair (mem_FP_pair d (mem_FP_pair width p)) j)
  have total := (d.add (.constant 1)).mul (width.add (.constant 1))
  have cap := targetRootAllowance_unary degree width precision constant power
  refine mem_FP_of_eq (startIndexedPhase_mem_FP machine false true (Record := fun _ => 0)
    (constFn_mem_FP []) shape position total cap coeff) fun x => ?_
  simp only [endpointRootCall, rootBitLiteralLength, Nat.fromBitsLE_bits, List.singleton_append,
    rootCallMode, Function.comp_apply, Bool.decide_eq_true]

/-- A canonical request starts precisely the selected indexed circuit output with the dense
coefficient literals left virtual. -/
theorem endpointRootCall_spec {k : ℕ} (machine : TM k) (constant power : ℕ)
    (context : List Bool) (factor width slot : ℕ) (data : RootApproximationData)
    (index : Fin data.degree) (fit : data.coefficientBits = (width + 1) * factor)
    (mode : Bool) (bit : ℕ) :
    let coefficients := pair context (pair factor.bits (pair width.bits slot.bits))
    let metadata := pair coefficients (pair data.precision.bits index.val.bits)
    let word := pair metadata (pair data.degree.bits (mode :: bit.bits))
    let shape := mode :: pair data.shape index.val.bits
    let address := if mode then bit else data.bitIndex index false 0
    endpointRootCall machine constant power word = startIndexedPhase machine false true 0
      shape address data.literals.length (constant * data.parameterSize ^ power) coefficients := by
  cases mode <;>
    simp only [endpointRootCall, rootCallDegree, rootCallWidth, rootCallInputWidth, rootCallFactor,
      rootCallCoefficient, rootCallMetadata, rootCallParameter, rootCallPrecision, rootCallRoot,
      rootCallMode, rootCallBit, pairFst_pair, pairSnd_pair, Nat.fromBitsLE_bits,
      List.drop_succ_cons, List.drop_zero, List.getElem?_cons_zero, Option.getD_some,
      Bool.false_eq_true, ite_false, ite_true, RootApproximationData.shape,
      RootApproximationData.parameterSize, RootApproximationData.bitIndex,
      RootApproximationData.numeratorBits, Bool.toNat_false, Nat.add_zero,
      targetRootAllowance, rootBitLiteralLength, RootApproximationData.literals_length, fit]
  rfl

end Sandwich
