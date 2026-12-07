import SchubertSandwich.Paper.ConditionalEndpointSelected
import SchubertSandwich.Paper.ConditionalEndpointPresenceExecute
import SchubertSandwich.Paper.ConditionalEndpointWorkerCharges
import SchubertSandwich.Paper.ConditionalEndpointBootSpec
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.OracleRecordOrbit

/-! # Select an endpoint candidate in a bounded packed run -/

noncomputable section

namespace Sandwich

open Complexity PolynomialSystems RelativizedClasses

/-- The main controller uses one budget for the scans, the two virtual work states and the leaf. -/
def endpointPackedFrameBudget {q k : ℕ} (qe : TM q) (roots : TM k) (b leafCost : Polynomial ℕ)
    (gp rp qPower qConstant rPower rConstant : ℕ) (source : List Bool) : ℕ :=
  endpointFrameBudget qe roots b gp rp qPower qConstant rPower rConstant source +
    leafCost.eval (4 * endpointAddressBudget b gp source) + 4

/-- The stack budget is polynomial in the compact chart length. -/
theorem endpointPackedFrameBudget_unary {q k : ℕ} (qe : TM q) (roots : TM k) (b leafCost :
  Polynomial ℕ)
    (gp rp qPower qConstant rPower rConstant : ℕ) :
    UnaryFn (endpointPackedFrameBudget qe roots b leafCost gp rp qPower qConstant rPower
      rConstant) :=
  ((endpointFrameBudget_unary qe roots b gp rp qPower qConstant rPower rConstant).add
    (polynomial_eval_unary leafCost ((UnaryFn.const 4).mul (endpointAddressBudget_unary b gp)))).add
    (.const 4)

section

variable {q k : ℕ} (qe : TM q) (roots : TM k) (b leafCost : Polynomial ℕ)
  (gp rp qPower qConstant rPower rConstant : ℕ) (source : List Bool)

local notation "allow" => endpointQEAllowance b rp qPower qConstant
local notation "F" => endpointMachineFactor b gp source
local notation "W" => endpointMachineWidth b source
local notation "mu" => endpointMachinePrecision b source
local notation "lim" => endpointMachineNumeratorWidth b gp source
local notation "frm" =>
  endpointPackedFrameBudget qe roots b leafCost gp rp qPower qConstant rPower rConstant source
local notation "op" => endpointProgram qe roots b gp allow rConstant rPower

private theorem scanFrame_space :
    1024 * endpointAddressBudget b gp source ≤ frm := by
  dsimp only [endpointPackedFrameBudget, endpointFrameBudget]
  omega

private theorem readerFrame_space :
    endpointFrameBudget qe roots b gp rp qPower qConstant rPower rConstant source ≤ frm := by
  unfold endpointPackedFrameBudget
  omega

attribute [local irreducible] endpointProgram endpointFoundDegree in
/-- Evaluate a selected atom and root, with the external request's length already checked. -/
theorem endpointProgram_candidate (A : Set ℕ) (start pivot : ℕ)
    (hstart : start ≤ Nat.fromBitsLE (targetMachineLengthWord source))
    (hpivot : pivot ≤ targetMachineDimension source)
    (output : RealQEOutput) (bounds : RenegarOutputBounds output F W)
    (ordinal : Fin output.flatten.length) (selected : UnivariateSignAtom)
    (which : output.flatten.get ordinal = selected) (nonzero : selected.polynomial ≠ 0)
    (coeff : ∀ i, integerMagnitudeWidth (selected.polynomial.coeff i) ≤ endpointMachineMagnitude b
      gp source)
    (root : Fin (endpointRootData selected.polynomial nonzero (endpointMachineMagnitude b gp source)
      mu coeff).degree) (request : DyadicBitRequest)
    (requestFits : request.code.length ≤ endpointRequestLength mu lim) :
    let context := pair source (pair start.bits pivot.bits)
    let D := endpointRootData selected.polynomial nonzero (endpointMachineMagnitude b gp source)
      mu coeff
    let num := (D.neffRealNumerators root).1
    let shape := endpointRootCircuitShape D root
    let rootSpace := rConstant * D.parameterSize ^ rPower
    let program := (op).withOracle A
    let eval := RecordEvaluatesWithin (controller := program.controller) id frm
    let call := fun i : ℕ => endpointQEPhase qe b allow (pair context i.bits)
    let fields := pair (pair (mu).bits root.val.bits) request.code
    let metadata := pair context (pair (F).bits (pair (W).bits fields))
    (∀ i : Fin (output.outputWord F W).length,
      program.controller.index (call i.val) = recordPhaseRank 4 0 1 ∧
        eval (call i.val) ((output.outputWord F W).get i)) →
    (∀ j : Fin D.numeratorBits,
      DecidesBitWithin roots (indexedReadRequest (true :: shape) j.val D.literals)
        (num.natAbs.testBit j.val) rootSpace) →
    DecidesBitWithin roots (indexedReadRequest (false :: shape) (D.bitIndex root false 0)
      D.literals)
      (decide (num < 0)) rootSpace →
    eval (endpointPresenceFrame 0 (F * F) 0 ordinal.val metadata false)
      (request.read num (mu + 2)) := by
  intro context D num shape rootSpace program eval call fields metadata readQ readR signR
  have selectedMem : selected ∈ output.flatten := which ▸ List.get_mem output.flatten ordinal
  have degreeFit : selected.polynomial.natDegree ≤ F := (bounds.2.2 selected selectedMem).1
  have rootFit : root.val ≤ F := root.isLt.le.trans degreeFit
  have ordFit : ordinal.val ≤ F := ordinal.isLt.le.trans bounds.2.1
  obtain ⟨presenceFit, subs⟩ := endpointScanFrames_le b gp source start pivot root.val ordinal.val
    request hstart hpivot rootFit ordFit requestFits
  have pres (cursor : ℕ) (hc : cursor ≤ F * F) (skip : ℕ) (hs : skip ≤ ordinal.val) (seen : Bool) :=
    (presenceFit cursor hc skip hs seen).trans
      (scanFrame_space qe roots b leafCost gp rp qPower qConstant rPower rConstant source)
  apply endpointProgram_presence_evaluates qe roots b gp allow rConstant rPower A context fields
    output F W frm bounds ordinal (request.read num (mu + 2)) readQ pres
  intro row column atom
  have same : output[row.val]?.bind (fun xs => xs[column.val]?) = some selected := by rwa [which]
    at atom
  obtain ⟨c, a, hc, ha, equal⟩ := endpointOutputSlot_indices output row.val column.val selected same
  clear which
  subst selected
  have hclause : c.val < F := hc ▸ row.isLt
  have hslot : a.val < F := ha ▸ column.isLt
  have cursorFit : c.val * F + a.val ≤ F * F := by
    calc
      _ ≤ c.val * F + F := Nat.add_le_add_left hslot.le _
      _ = c.val.succ * F := (Nat.succ_mul _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hclause)
  obtain ⟨degreeCharge, resultCharge⟩ := subs _ cursorFit
  rw [← hc, ← ha]
  refine endpointProgram_selected_evaluates qe roots b gp allow rConstant rPower A context output
    F W
    mu frm c a hclause hslot bounds nonzero coeff root request readQ readR signR
    (fun mode j hj => ?_) (fun degree hd cursor hi found => ?_) (fun cursor hi done scan mode bit
      => ?_)
  · apply (endpointRoot_charge qe roots b gp rp qPower qConstant rPower rConstant source start
      pivot _
      hstart hpivot cursorFit D root degreeFit rfl rfl mode j hj).trans
    exact readerFrame_space qe roots b leafCost gp rp qPower qConstant rPower rConstant source
  · exact (degreeCharge degree hd cursor hi found).trans
      (scanFrame_space qe roots b leafCost gp rp qPower qConstant rPower rConstant source)
  · exact (resultCharge D.degree degreeFit cursor hi done scan mode bit).trans
      (scanFrame_space qe roots b leafCost gp rp qPower qConstant rPower rConstant source)

end

end Sandwich
