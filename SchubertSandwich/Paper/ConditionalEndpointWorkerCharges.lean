import SchubertSandwich.Paper.ConditionalEndpointFrameLengths
import SchubertSandwich.Paper.ConditionalEndpointLiteralWorker
import SchubertSandwich.Paper.ConditionalEndpointStack
import SchubertSandwich.RelativizedClasses.CircuitIteration.PackedOracleCapacity

/-! # Charge the two virtual readers and the resolved membership leaf -/

namespace Sandwich

open Complexity PolynomialSystems RelativizedClasses CircuitIteration

variable {q k : ℕ} (elimination : TM q) (roots : TM k) (b : Polynomial ℕ)
    (gp rp qPower qConstant rPower rConstant : ℕ) (source : List Bool)

local notation "budget" =>
  endpointFrameBudget elimination roots b gp rp qPower qConstant rPower rConstant source
local notation "addresses" => endpointAddressBudget b gp source
local notation "coeffWidth" => endpointMachineWidth b source
local notation "factor" => endpointMachineFactor b gp source
local notation "precision" => endpointMachinePrecision b source
local notation "magnitude" => endpointMachineMagnitude b gp source

private theorem endpointFrame_address :
    addresses = source.length + (endpointMachineShape b source).wire.length +
      (endpointMachineShape b source).literalLength.size + (factor).size + (coeffWidth).size +
      (magnitude).size + (precision).size + (Nat.fromBitsLE (targetMachineLengthWord source)).size +
      (targetMachineDimension source).size +
      endpointRequestLength precision (endpointMachineNumeratorWidth b gp source) + 20 := rfl

private theorem rootFrame_charge (fields qe root qeWindow rootWindow head literal space code live
  : ℕ)
    (positive : 1 ≤ fields) (hword : head + literal ≤ 64 * fields)
    (hcode : code ≤ 16 * fields) (hspace : space ≤ root) (hlive : live ≤ rootWindow) :
    6 * (head + literal + space) + 2 * code + 24 + live ≤
      1024 * (fields + qe + root) + qeWindow + rootWindow := by
  omega

/-- The Renegar header and bounded virtual configuration fit a single local frame. -/
theorem endpointElimination_charge (output : RealQEOutput) (start pivot : ℕ)
    (hs : start ≤ Nat.fromBitsLE (targetMachineLengthWord source))
    (hp : pivot ≤ targetMachineDimension source) :
    let S := endpointMachineShape b source
    let allowance := endpointQEAllowance b rp qPower qConstant source
    let context := pair source (pair start.bits pivot.bits)
    ∀ i : Fin (output.outputWord factor coeffWidth).length,
      6 * ((indexedWorkerHeader S.wire i.val).length + S.literalLength.size + allowance) +
        2 * context.length + 24 +
        windowStateWidth q (Fintype.card elimination.Q) (allowance + 3) ≤ budget := by
  intro S allowance context i
  have startBits := Nat.size_le_size hs
  have pivotBits := Nat.size_le_size hp
  have readBits := (Nat.size_le_size i.isLt.le).trans (endpointOutput_size_le output factor
    coeffWidth)
  change i.val.size ≤ 3 * (factor).size + (magnitude).size + 12 at readBits
  rw [endpointIndexedHeader_length]
  simp only [context, pair_length, Nat.size_eq_bits_len]
  unfold endpointFrameBudget
  rw [endpointFrame_address b gp source]
  change _ ≤ 1024 * (_ + allowance + _) +
    windowStateWidth q (Fintype.card elimination.Q) (allowance + 3) + _
  dsimp only [S]
  omega

/-- The root machine's allowance is monotone in the degree and the packed window size. -/
theorem endpointRoot_charge (start pivot slot : ℕ)
    (hs : start ≤ Nat.fromBitsLE (targetMachineLengthWord source))
    (hp : pivot ≤ targetMachineDimension source)
    (hslot : slot ≤ factor * factor) (D : RootApproximationData) (root : Fin D.degree)
    (hd : D.degree ≤ factor) (hw : D.coefficientBits = magnitude)
    (hμ : D.precision = precision) (mode : Bool) (j : ℕ) (hj : j < D.numeratorBits) :
    let context := pair source (pair start.bits pivot.bits)
    let coeff := pair context (pair (factor).bits (pair (coeffWidth).bits slot.bits))
    let header := indexedWorkerHeader (mode :: endpointRootCircuitShape D root)
      (if mode then j else D.bitIndex root false 0)
    let space := rConstant * D.parameterSize ^ rPower
    6 * (header.length + D.literals.length.size + space) + 2 * coeff.length + 24 +
      windowStateWidth k (Fintype.card roots.Q) (space + 3) ≤ budget := by
  intro context coeff header space
  let room := targetRootAllowance factor magnitude precision rConstant rPower
  have space_le : space ≤ room := by
    have deg := Nat.size_le_size hd
    unfold room targetRootAllowance space RootApproximationData.parameterSize
    rw [hw, hμ]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have win : windowStateWidth k (Fintype.card roots.Q) (space + 3) ≤
      windowStateWidth k (Fintype.card roots.Q) (room + 3) := by
    unfold windowStateWidth
    exact Nat.add_le_add_left (Nat.add_le_add_left
      (Nat.mul_le_mul_right 3 (Nat.mul_le_mul_left (k + 2) (by omega))) _) _
  have headerFit := endpointRootHeader_le D root mode hj hd hw hμ
  change header.length ≤ 32 * (factor).size + 20 * (magnitude).size + 12 * (precision).size + 122
    at headerFit
  have lit : D.literals.length.size ≤ (factor).size + (magnitude).size + 4 := by
    rw [RootApproximationData.literals_length, hw]
    have d := (size_add_bound D.degree 1).trans
      (show max D.degree.size (1 : ℕ).size + 1 ≤ (factor).size + 2 by
        have hh := Nat.size_le_size hd
        rw [Nat.size_one]
        omega)
    have m := size_add_bound magnitude 1
    rw [Nat.size_one] at m
    exact (size_multiply_bound _ _).trans (by omega)
  have ss := Nat.size_le_size hs
  have ps := Nat.size_le_size hp
  have slotSize := (Nat.size_le_size hslot).trans (size_multiply_bound factor factor)
  have addr := endpointFrame_address b gp source
  have pos : 1 ≤ addresses := by omega
  have words : header.length + D.literals.length.size ≤ 64 * addresses := by omega
  have ctx : coeff.length ≤ 16 * addresses := by
    simp only [coeff, context, pair_length, Nat.size_eq_bits_len]
    omega
  exact rootFrame_charge _ _ _ _ _ _ _ _ _ _ pos words ctx space_le win

/-- A literal request contains only a source, the block and pivot addresses, and one
indexed input position. An FP bound therefore controls every membership leaf. -/
theorem endpointLeaf_charge (leafCost : Polynomial ℕ)
    (fits : ∀ x, (endpointLiteralWorker b x).length ≤ leafCost.eval x.length)
    (start pivot i : ℕ) (hs : start ≤ Nat.fromBitsLE (targetMachineLengthWord source))
    (hp : pivot ≤ targetMachineDimension source) (hi : i < (endpointMachineShape b
      source).literalLength) :
    let context := pair source (pair start.bits pivot.bits)
    (endpointOracleLeaf ((endpointLiteralWorker b (pair context i.bits)).drop 1)).length ≤
      leafCost.eval (4 * addresses) + 4 := by
  intro context
  let arg := pair context i.bits
  have h := fits arg
  have dst : (endpointOracleLeaf ((endpointLiteralWorker b arg).drop 1)).length =
      ((endpointLiteralWorker b arg).drop 1).length + 4 := by
    simp only [endpointOracleLeaf, phasedRecordFrame, pair_length, Nat.size_eq_bits_len,
      Nat.size_zero,
      List.length_cons]
    omega
  have startBits := Nat.size_le_size hs
  have pivotBits := Nat.size_le_size hp
  have iBits := Nat.size_le_size hi.le
  have inputFits : arg.length ≤ 4 * addresses := by
    rw [endpointFrame_address b gp source]
    simp only [arg, context, pair_length, Nat.size_eq_bits_len]
    omega
  rw [dst, List.length_drop]
  exact Nat.add_le_add_right ((Nat.sub_le _ _).trans (h.trans (PackedOracleTransforms.eval_mono _
    inputFits))) 4

end Sandwich
