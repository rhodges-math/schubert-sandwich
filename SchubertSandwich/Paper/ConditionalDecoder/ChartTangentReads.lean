import SchubertSandwich.Paper.ConditionalDecoder.ChartTangentWords
import SchubertSandwich.Paper.ConditionalDecoder.ChartPublishedWire

/-! # Numbered operand reads for the forward chart derivative -/

noncomputable section

namespace Sandwich

open Complexity Encodings

/-- The derivative of an original chart coordinate is its coordinate-basis value. -/
def chartBasisWord (j : ℕ) (wire : List Bool) : List Bool :=
  chartLiteralWord (chartRationalWord (if Nat.fromBitsLE (wire.drop 1) = j then 1 else 0))

/-- A chart basis value is one literal, chosen by comparing the two coordinate numbers. -/
theorem chartBasisWord_mem_FP {J : List Bool → ℕ} {W : List Bool → List Bool}
    (hj : UnaryFn J) (hw : W ∈ FP) :
    (fun x => chartBasisWord (J x) (W x)) ∈ FP := by
  have a := drop_mem_FP hw (UnaryFn.const 1)
  have b := bits_mem_FP hj
  have eq := ((RelativizedClasses.binaryAddressLt_fpPred a b).not.and
    (RelativizedClasses.binaryAddressLt_fpPred b a).not).of_iff
    (q := fun x => Nat.fromBitsLE ((W x).drop 1) = J x) fun x => by
    simp only [Nat.fromBitsLE_bits]
    omega
  refine mem_FP_of_eq (FPPred.ite_mem_FP eq (constFn_mem_FP (chartLiteralWord
    (chartRationalWord 1)))
    (constFn_mem_FP (chartLiteralWord (chartRationalWord 0)))) fun x => ?_
  unfold chartBasisWord
  split <;> rfl

/-- A tangent of an old gate is a scalar in the corresponding completed derivative row. -/
def chartTangentOperand (coordinates j : ℕ) (rows operand : List Bool) : List Bool :=
  let idx := min (Nat.fromBitsLE (operand.drop 1)) (pairFst rows).length
  if operand[0]?.getD false then
    chartVariableWord (chartPublishedWireIndex coordinates (bitstringListAt (bitstringListAt
      rows idx) j))
  else chartBasisWord j operand

/-- All output requests are clamped by the materialized table before using a unary lookup. -/
theorem chartTangentOperand_mem_FP {C J : List Bool → ℕ} {T W : List Bool → List Bool}
    (hc : UnaryFn C) (hj : UnaryFn J) (ht : T ∈ FP) (hw : W ∈ FP) :
    (fun x => chartTangentOperand (C x) (J x) (T x) (W x)) ∈ FP := by
  have offset := drop_mem_FP hw (UnaryFn.const 1)
  have cap := UnaryFn.length (mem_FP_comp ht pairFst_mem_FP)
  have hrow := bitstringListAt_mem_FP ht (UnaryFn.fromBitsLE_min offset cap)
  have hgate := chartSavedExpression_mem_FP (bits_mem_FP hc) hrow hj
  refine mem_FP_of_eq (FPPred.ite_mem_FP (FPPred.getBit hw (UnaryFn.const 0)) hgate
    (chartBasisWord_mem_FP hj hw)) fun x => ?_
  simp only [chartTangentOperand, Nat.fromBitsLE_bits, Function.comp_apply]

/-- A packed primal gate descriptor can be read as an expression in the extended program. -/
theorem chartPrimalOperand_mem_FP {C : List Bool → ℕ} {W : List Bool → List Bool}
    (hc : UnaryFn C) (hw : W ∈ FP) :
    (fun x => chartVariableWord (chartPublishedWireIndex (C x) (W x))) ∈ FP := by
  have hcode := chartPublishedWireIndex_bits_mem_FP (bits_mem_FP hc) hw
  simpa only [Nat.fromBitsLE_bits] using chartVariableWord_mem_FP hcode

/-- The original arithmetic descriptor supplies both operand numbers and its operation tag. -/
def chartTangentTerm (coordinates extended j : ℕ) (rows gate : List Bool) : List Bool :=
  let operands := gate.drop 3
  let a := pairFst operands
  let b := pairSnd operands
  chartTangentWord extended (gate.take 3)
    (chartVariableWord (chartPublishedWireIndex coordinates a))
    (chartVariableWord (chartPublishedWireIndex coordinates b))
    (chartTangentOperand coordinates j rows a) (chartTangentOperand coordinates j rows b)

/-- The complete gate template reads two primal and two derivative descriptors in polynomial
time. -/
theorem chartTangentTerm_mem_FP {C E J : List Bool → ℕ} {T G : List Bool → List Bool}
    (hc : UnaryFn C) (he : UnaryFn E) (hj : UnaryFn J) (ht : T ∈ FP) (hg : G ∈ FP) :
    (fun x => chartTangentTerm (C x) (E x) (J x) (T x) (G x)) ∈ FP := by
  have fields := drop_mem_FP hg (UnaryFn.const 3)
  have tag := take_mem_FP hg (UnaryFn.const 3)
  have a := mem_FP_comp fields pairFst_mem_FP
  have b := mem_FP_comp fields pairSnd_mem_FP
  have raw := chartTangentWord_mem_FP (bits_mem_FP he) tag
    (chartPrimalOperand_mem_FP hc a) (chartPrimalOperand_mem_FP hc b)
    (chartTangentOperand_mem_FP hc hj ht a) (chartTangentOperand_mem_FP hc hj ht b)
  simpa only [chartTangentTerm, Nat.fromBitsLE_bits, Function.comp_apply] using raw

end Sandwich
