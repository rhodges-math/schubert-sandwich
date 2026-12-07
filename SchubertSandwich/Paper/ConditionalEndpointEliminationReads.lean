import SchubertSandwich.Paper.ConditionalEndpointEliminationExecute
import SchubertSandwich.Paper.ConditionalEndpointProgramSpec
import SchubertSandwich.Paper.ConditionalDecoder.RenegarIndexedOutput

/-! # Indexed reads of the uniform elimination output with the paper's exact inputs -/

namespace Sandwich

open Complexity PolynomialSystems RelativizedClasses

/-- The compact shape contains the variable, atom and Boolean counts of the same formula. -/
theorem endpointMachineGeometry_eq (b : Polynomial ℕ) (source : List Bool) (F : RealQEFormula)
    (shape : endpointMachineShape b source = F.shape 2 (endpointMachineWidth b source)) :
    endpointMachineGeometry b source = F.geometrySize 2 := by
  unfold endpointMachineGeometry
  rw [shape]
  rfl

/-- Each requested bit of the padded Renegar output is physically read from virtual literals. -/
theorem endpointProgram_elimination_reads {ι : Type*} {f d L q k : ℕ}
    {source : List Bool} {p : TargetRationalProgram ι} {free : ι ≃ Fin f}
    {literals : RationalProgramLiterals p} {lo : ι → ℤ} {out : Fin d → Fin p.size}
    {Dout : Fin d → ι → Fin p.size} {m : Fin d → Fin (targetRadiusExponent d L + 1)}
    (elimination : TM q) (roots : TM k) (b : Polynomial ℕ)
    (gp rp qPower qConstant rPower rConstant budget : ℕ)
    (data : TargetSlabReadback source p free literals lo out Dout m) (start : ℕ) (pivot : Fin d)
    (full : Bool) (wholeChart : (!(chartPacketFace (targetMachineChartSource source))[0]?.getD
      false) =
      full) (positive : 0 < endpointMachineSpacing b source) (table : Fin L → Bool)
    (output : RealQEOutput) :
    let spacing := endpointMachineSpacing b source
    let F := endpointEliminationFormula p free literals.literal lo out Dout pivot full spacing
      start table m
    let width := endpointMachineWidth b source
    let factor := endpointMachineFactor b gp source
    let allow := endpointQEAllowance b rp qPower qConstant
    let context := pair source (pair start.bits pivot.val.bits)
    let op := endpointProgram elimination roots b gp allow rConstant rPower
    let program := op.withOracle (endpointPrefixOracle start table)
    (∀ i : Fin (output.outputWord factor width).length,
      DecidesBitWithin elimination (indexedReadRequest (F.shape 2 width).wire i.val
        (F.inputWord 2 width)) ((output.outputWord factor width).get i) (allow source)) →
    (∀ i < (F.inputWord 2 width).length,
      (endpointOracleLeaf ((endpointLiteralWorker b (pair context i.bits)).drop 1)).length ≤
        budget) →
    (∀ i : Fin (output.outputWord factor width).length,
      6 * ((indexedWorkerHeader (F.shape 2 width).wire i.val).length +
        (F.inputWord 2 width).length.size + allow source) + 2 * context.length + 24 +
        windowStateWidth q (Fintype.card elimination.Q) (allow source + 3) ≤ budget) →
    ∀ i : Fin (output.outputWord factor width).length,
      let call := endpointQEPhase elimination b allow (pair context i.val.bits)
      program.controller.index call = recordPhaseRank 4 0 1 ∧
        RecordEvaluatesWithin (controller := program.controller) id budget call
          ((output.outputWord factor width).get i) := by
  intro spacing F width factor allow context op program read leaves charge i call
  have widthEq : width = endpointCoefficientWidth spacing d L 4 := by
    dsimp only [width, endpointMachineWidth]
    rw [data.dimension, data.tableLength]
  refine ⟨?_, ?_⟩
  · change Nat.fromBitsLE (phasedRecordIndex call) = _
    dsimp only [call, endpointQEPhase, startIndexedPhase]
    exact phasedRecordIndex_spec true false 0 _
  · have decided := read i
    have fit := charge i
    have work := leaves
    let position := i.val
    let value := (output.outputWord factor width).get i
    change DecidesBitWithin elimination
      (indexedReadRequest (F.shape 2 width).wire position (F.inputWord 2 width)) value _ at decided
    change 6 * ((indexedWorkerHeader (F.shape 2 width).wire position).length +
      (F.inputWord 2 width).length.size + allow source) + 2 * context.length + 24 +
      windowStateWidth q (Fintype.card elimination.Q) (allow source + 3) ≤ budget at fit
    rw [widthEq] at decided work fit
    exact endpointQEPhase_evaluates elimination roots b allow (endpointProgramBoot b gp)
      (endpointRootLiteralCall elimination b allow)
      (endpointProgramAction elimination roots b allow rConstant rPower) endpointProgramResume
      data start pivot full wholeChart positive table position budget value decided work fit

end Sandwich
