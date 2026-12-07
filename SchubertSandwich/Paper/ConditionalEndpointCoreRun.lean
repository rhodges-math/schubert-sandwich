import SchubertSandwich.Paper.ConditionalEndpointCandidate
import SchubertSandwich.Paper.ConditionalEndpointEliminationReads
import SchubertSandwich.Paper.ConditionalEndpointInputSize
import SchubertSandwich.Paper.ConditionalEndpointSourceParameters

/-! # The indexed endpoint program computes the bits of the selected dyadic approximant -/

namespace Sandwich

open Complexity Encodings PolynomialSystems RelativizedClasses Schubert.FinPermutation

local notation "d[" n "]" => (2 * (n * n))

/-- A compact query and the two indexed machines determine a bounded packed endpoint run. -/
def EndpointShortRun {q k : ℕ} (qe : TM q) (roots : TM k)
    (b leafCost : Polynomial ℕ) (gp rp qPower qConstant rPower rConstant : ℕ)
    {n L : ℕ}
    (u v w : Equiv.Perm (Fin n)) (chart : TargetChart n)
    (table : Fin L → Bool) (m : Fin d[n] → Fin (targetRadiusExponent d[n] L + 1))
    (start : ℕ) (pivot : Fin d[n])
    (p : TargetRationalProgram chart.normalizedSigns.Free)
    (lits : RationalProgramLiterals p) (out : Fin d[n] → Fin p.size)
    (Dout : Fin d[n] → chart.normalizedSigns.Free → Fin p.size) (output : RealQEOutput) : Prop :=
    let allow := endpointQEAllowance b rp qPower qConstant
    let op := endpointProgram qe roots b gp allow rConstant rPower
    let c := chart.normalizedSigns
    let source := targetDecoderMachineWord n L (targetDecoderAdvice ![u, v, w] c m []) []
    let width := endpointMachineWidth b source
    let factor := endpointMachineFactor b gp source
    let μ := endpointMachinePrecision b source
    let limit := endpointMachineNumeratorWidth b gp source
    let budget := endpointPackedFrameBudget qe roots b leafCost gp rp qPower qConstant rPower
      rConstant source
    let formula := endpointEliminationFormula p c.freeOrder lits.literal (compiledChartLower c)
      out Dout pivot
      c.face.isNone (endpointMachineSpacing b source) start table m
    TargetSlabReadback source p c.freeOrder lits (compiledChartLower c) out Dout m →
    RenegarOutputBounds output factor width →
    (∀ x, (endpointLiteralWorker b x).length ≤ leafCost.eval x.length) →
    (∀ i : Fin (output.outputWord factor width).length, DecidesBitWithin qe
      (indexedReadRequest (formula.shape 2 width).wire i.val (formula.inputWord 2 width))
      ((output.outputWord factor width).get i) (allow source)) →
    ∀ (index : Fin output.flatten.length)
      (nonzero : (output.flatten.get index).polynomial ≠ 0)
      (coeff : ∀ i, integerMagnitudeWidth ((output.flatten.get index).polynomial.coeff i) ≤
        (width + 1) * factor),
      let D := endpointRootData (output.flatten.get index).polynomial nonzero ((width + 1) * factor)
        μ coeff
      ∀ (root : Fin D.degree) (request : DyadicBitRequest),
        let numerator := (D.neffRealNumerators root).1
        let shape := endpointRootCircuitShape D root
        let space := rConstant * D.parameterSize ^ rPower
        let input := encodeEndpointBit u v w chart m start index.val root.val request
        let A := endpointPrefixOracle start table
        request.code.length ≤ endpointRequestLength μ limit →
        (∀ j : Fin D.numeratorBits,
          DecidesBitWithin roots (indexedReadRequest (true :: shape) j.val D.literals)
            (numerator.natAbs.testBit j.val) space) →
        DecidesBitWithin roots (indexedReadRequest (false :: shape) (D.bitIndex root false 0)
          D.literals)
          (decide (numerator < 0)) space →
         op.PackedDecidesWithin A input (request.read numerator (μ + 2))
           (max (input.length + 2) (2 * (4 * (2 * budget + 2) + 2)))

attribute [local irreducible] endpointEliminationFormula RealQEOutput.outputWord endpointProgram
  targetDecoderMachineWord targetDecoderAdvice in
/-- The selected approximant is evaluated by a bounded packed endpoint run. -/
theorem endpointProgram_shortRun {q k : ℕ} (qe : TM q) (roots : TM k)
    (b leafCost : Polynomial ℕ) (gp rp qPower qConstant rPower rConstant : ℕ)
    {n L : ℕ} (hn : 2 ≤ n)
    (u v w : Equiv.Perm (Fin n)) (chart : TargetChart n)
    (table : Fin L → Bool) (m : Fin d[n] → Fin (targetRadiusExponent d[n] L + 1))
    (start : ℕ) (hs : start ≤ L) (pivot : Fin d[n])
    (hp : pivot ∈ (targetScoreOrder (fun i => (m i).val) start).head?) (positive : 0 < b.eval n)
    (p : TargetRationalProgram chart.normalizedSigns.Free)
    (lits : RationalProgramLiterals p) (out : Fin d[n] → Fin p.size)
    (Dout : Fin d[n] → chart.normalizedSigns.Free → Fin p.size) (output : RealQEOutput) :
    EndpointShortRun qe roots b leafCost gp rp qPower qConstant rPower rConstant
      u v w chart table m start pivot p lits out Dout output := by
  unfold EndpointShortRun
  intro allow op c source width factor μ limit budget formula data bounds leafFits readQ index
    nonzero coeff D root request numerator shape space input A small readR signR
  obtain ⟨dim, len, spacing, _, face⟩ := endpointSource_parameters hn b u v w chart m
  have starts : start ≤ Nat.fromBitsLE (targetMachineLengthWord source) := by rwa [len]
  have pivots : pivot.val ≤ targetMachineDimension source := by rw [dim]; exact pivot.isLt.le
  have shapeEq : endpointMachineShape b source = formula.shape 2 width := by
    have hs := endpointMachineShape_spec data b start pivot c.face.isNone table
    have hwidth : width = endpointCoefficientWidth (endpointMachineSpacing b source) d[n] L 4 := by
      dsimp only [width, endpointMachineWidth]
      rw [dim, len]
    exact hs.trans (congrArg (formula.shape 2) hwidth.symm)
  have litEq : (endpointMachineShape b source).literalLength = (formula.inputWord 2 width).length
    := by
    rw [shapeEq, formula.inputWord_length_literalLength]
  let context := pair source (pair start.bits pivot.val.bits)
  have leafBudget : leafCost.eval (4 * endpointAddressBudget b gp source) + 4 ≤ budget := by
    dsimp only [budget, endpointPackedFrameBudget]
    omega
  have baseBudget : endpointFrameBudget qe roots b gp rp qPower qConstant rPower rConstant
      source ≤ budget := by
    dsimp only [budget, endpointPackedFrameBudget]
    omega
  have leaves (i : ℕ) (hi : i < (formula.inputWord 2 width).length) :
      (endpointOracleLeaf ((endpointLiteralWorker b (pair context i.bits)).drop 1)).length ≤
        budget := by
    have position : i < (endpointMachineShape b source).literalLength := by rwa [litEq]
    exact (endpointLeaf_charge b gp source leafCost leafFits start pivot.val i starts pivots
      position).trans leafBudget
  have qeCharge (i : Fin (output.outputWord factor width).length) :
      6 * ((indexedWorkerHeader (formula.shape 2 width).wire i.val).length +
        (formula.inputWord 2 width).length.size + allow source) + 2 * context.length + 24 +
        windowStateWidth q (Fintype.card qe.Q) (allow source + 3) ≤ budget := by
    have h := endpointElimination_charge qe roots b gp rp qPower qConstant rPower rConstant source
      output start pivot.val starts pivots i
    rw [← litEq, ← shapeEq]
    exact h.trans baseBudget
  have positiveSpacing : 0 < endpointMachineSpacing b source := by rwa [spacing]
  let program := op.withOracle A
  have reads (i : Fin (output.outputWord factor width).length) :
      let call := endpointQEPhase qe b allow (pair context i.val.bits)
      program.controller.index call = recordPhaseRank 4 0 1 ∧
        RecordEvaluatesWithin (controller := program.controller) id budget call
          ((output.outputWord factor width).get i) :=
    endpointProgram_elimination_reads qe roots b gp rp qPower qConstant rPower rConstant
      budget data start pivot c.face.isNone face positiveSpacing table output readQ leaves
        qeCharge i
  let fields := pair (pair μ.bits root.val.bits) request.code
  let metadata := pair context (pair factor.bits (pair width.bits fields))
  let frame := endpointPresenceFrame 0 (factor * factor) 0 index.val metadata false
  have finished : RecordEvaluatesWithin (controller := program.controller) id budget frame
      (request.read numerator (μ + 2)) :=
    endpointProgram_candidate qe roots b leafCost gp rp qPower qConstant rPower rConstant
      source A start pivot.val starts pivots output bounds index (output.flatten.get index) rfl
        nonzero
      coeff root request small reads readR signR
  have boot : op.stepOnFalse.boot input = true :: frame := by
    dsimp only [op]
    rw [endpointProgram_boot]
    exact endpointProgramBoot_spec hn b gp u v w chart m start index.val root.val hs request pivot
      hp small
  have ix : program.controller.index frame < 1 * 4 := by
    change Nat.fromBitsLE (program.index frame) < 1 * 4
    have indexEq : program.index = phasedRecordIndex :=
      endpointProgram_index qe roots b gp allow rConstant rPower A
    rw [indexEq]
    dsimp only [frame, endpointPresenceFrame]
    rw [phasedRecordIndex_spec]
    decide
  exact op.packedDecides_of_evaluates A (input := input) (frame := frame)
    (answer := request.read numerator (μ + 2)) (width := budget) (records := 1) (phases := 4)
    boot finished ix

end Sandwich
