import SchubertSandwich.Paper.ConditionalEndpointGrowth
import SchubertSandwich.Paper.ConditionalEndpointIndices
import SchubertSandwich.Paper.ConditionalEndpointCoreRun
import SchubertSandwich.Paper.ConditionalEndpointRootModes
import SchubertSandwich.RelativizedClasses.CircuitIteration.OracleBootSpace

/-! # Lemma 6.27 and the shared packed machine used by TableBit -/

noncomputable section

namespace Sandwich

open Complexity Encodings PolynomialSystems RelativizedClasses CircuitIteration
  Schubert.FinPermutation

local notation "d[" n "]" => (2 * (n * n))

attribute [local irreducible] endpointEliminationFormula RealQEOutput.outputWord
  targetDecoderMachineWord targetDecoderAdvice endpointProgram OracleBootLayout.standard in
/-- The same approximants and program certify physical membership and packed digit readout. -/
theorem conditionalEndpointBit_and_packed (b : Polynomial ℕ) :
    EndpointBitSpecification b ∧
    ∃ p : OracleRecordProgram, p.stepOnFalse.boot ∈ FP ∧ p.stepOnFalse.action ∈ FP ∧
      p.actionOnTrue ∈ FP ∧ p.stepOnFalse.index ∈ FP ∧ p.stepOnFalse.resume ∈ FP ∧
      p.request ∈ FP ∧ EndpointReadout b p.PackedDecidesWithin tableDigitRequest := by
  classical
  obtain ⟨gp, rp, family, uniform, indices⟩ := conditionalEndpointIndices
  obtain ⟨q, qe, qConstant, qPower, _, queryRead⟩ := borodinIndexedSimulation family uniform
  obtain ⟨k, roots, rConstant, rPower, _, rootRead⟩ := endpointRootIndexedModes
  let allow := endpointQEAllowance b rp qPower qConstant
  let op := endpointProgram qe roots b gp allow rConstant rPower
  obtain ⟨boot, no, yes, indexFP, resume, requestFP⟩ := endpointProgram_mem_FP qe roots b gp
    (endpointQEAllowance_unary b rp qPower qConstant) rConstant rPower
  obtain ⟨leafCost, leafFits⟩ := Cobham.output_length_poly_of_mem_FP (endpointLiteralWorker_mem_FP
    b)
  obtain ⟨framePower, frameFits⟩ := endpointUnary_powerBound
    (endpointPackedFrameBudget_unary qe roots b leafCost gp rp qPower qConstant rPower rConstant)
  obtain ⟨digitPower, digitFits⟩ := endpointUnary_powerBound (endpointMachineRequestLength_unary b
    gp)
  let indexPower := 54 * gp
  let clipPower := max 4 (max framePower (max digitPower indexPower)) + 8
  let limit : Polynomial ℕ := Polynomial.X ^ clipPower + Polynomial.X + 2
  let transforms : PackedOracleTransforms (op.packedRequest)
      (fun reply => recordWordRound (op.afterReply reply)) :=
    ⟨registerTransform (op.packedRequest_mem_FP requestFP),
      fun reply => registerTransform (op.packedAdvance_mem_FP reply boot no yes indexFP resume)⟩
  let physical := OracleBootLayout.standard transforms limit
  obtain ⟨budgetConstant, budgetPower, _, workspaceFits⟩ :=
    registerPolynomial_bound physical.workspacePolynomial 5
  let power := max clipPower (max indexPower (budgetPower + budgetConstant))
  have all : EndpointReadoutBy b (fun μ request A input answer space =>
      physical.machine.decidesBitWithin A input answer space ∧
        (tableDigitRequest μ request → op.PackedDecidesWithin A input answer space)) := by
    refine ⟨power, ?_⟩
    intro n ell hn hell L spacing hb μ τ u v w bal chart table start m zero pivot hp slab J y hy
    let N := n + ell
    have npos : 2 ≤ N := by dsimp [N]; omega
    have Npos : 0 < N := by omega
    have startFits : start.val + 1 ≤ L := Nat.succ_le_of_lt start.isLt
    let c := chart.normalizedSigns
    let source := targetDecoderMachineWord n L (targetDecoderAdvice ![u, v, w] c m []) []
    have projection : slab.admissibleProjection c (c.map u v w bal) τ = J :=
      chart.normalizedSigns_projection u v w bal slab τ
    have normalized : y ∈ slab.admissibleProjection c (c.map u v w bal) τ := projection.symm ▸ hy
    obtain ⟨p, lits, out, Dout, output, data, _, _, _, _, _, depth, gateWidth, outBounds, ⟨litFit,
      code⟩,
      choose⟩ := indices hn hell hb (Nat.succ_pos _) startFits u v w bal c table m zero pivot hp
    obtain ⟨selected, selectedSize, nonzero, coeffFit, root, rootSize, approximate⟩ := choose y
      normalized
    obtain ⟨dim, len, spacingEq, μeq, _⟩ := endpointSource_parameters hn b u v w chart m
    let width := endpointMachineWidth b source
    let factor := endpointMachineFactor b gp source
    let formula := endpointEliminationFormula p c.freeOrder lits.literal (compiledChartLower c)
      out Dout
      pivot c.face.isNone (endpointMachineSpacing b source) (start.val + 1) table m
    let symbolic := endpointEliminationFormula p c.freeOrder lits.literal (compiledChartLower c)
      out Dout
      pivot c.face.isNone spacing (start.val + 1) table m
    let symbolicWidth := endpointCoefficientWidth spacing d[n] L 4
    let symbolicFactor := 2 ^ ((symbolic.geometrySize 2 + 2) ^ gp)
    have formulaEq : formula = symbolic := by
      dsimp only [formula, symbolic]
      rw [spacingEq]
    have wEq : width = symbolicWidth := by
      dsimp only [width, endpointMachineWidth]
      rw [spacingEq, dim, len]
    have shapeEq : endpointMachineShape b source = formula.shape 2 width := by
      have h := endpointMachineShape_spec data b (start.val + 1) pivot c.face.isNone table
      change endpointMachineShape b source = formula.shape 2
        (endpointCoefficientWidth (endpointMachineSpacing b source) d[n] L 4) at h
      rw [spacingEq] at h
      exact h.trans (congrArg (formula.shape 2) wEq.symm)
    have geom := endpointMachineGeometry_eq b source formula shapeEq
    have fEq : factor = symbolicFactor := by
      dsimp only [factor, symbolicFactor, endpointMachineFactor]
      rw [geom, formulaEq]
    have bounds : RenegarOutputBounds output factor width := by
      rw [fEq, wEq]
      exact outBounds
    have coeff : ∀ i, integerMagnitudeWidth ((output.flatten.get selected).polynomial.coeff i) ≤
        (width + 1) * factor := by
      rw [fEq, wEq]
      exact coeffFit
    let D : RootApproximationData :=
      endpointRootData (output.flatten.get selected).polynomial nonzero ((width + 1) * factor)
      (endpointMachinePrecision b source) coeff
    have same : endpointMachinePrecision b source = μ := μeq
    let r : Fin D.degree := ⟨root.val, root.isLt⟩
    let numerator := (D.neffRealNumerators r).1
    have fitsNum : numerator.natAbs < 2 ^ endpointMachineNumeratorWidth b gp source :=
      D.neffRealNumerators_spec.2.2.2 r false
    have approx : |(numerator : ℝ) / (2 : ℝ) ^ (μ + 2) - sInf (connectedComponentIn J y)| ≤
        1 / (2 : ℝ) ^ (spacing * d[n] * L + 5) := by
      have matchWidth : (width + 1) * factor = (symbolicWidth + 1) * symbolicFactor := by
        rw [wEq, fEq]
      have matchNum := endpointRootNumerator_congr nonzero coeff coeffFit root matchWidth same
      change numerator = _ at matchNum
      rw [matchNum, ← projection]
      exact approximate
    let R := (symbolic.geometrySize 2 + (symbolicWidth + 2).size + 2) ^ rp
    have allowEq : allow source = qConstant *
        ((R + 1) * ((symbolic.shape 2 symbolicWidth).wire.length + 2 * R + 2)) ^ qPower := by
      dsimp only [allow, endpointQEAllowance]
      have machineWidth : endpointMachineWidth b source = symbolicWidth := wEq
      rw [shapeEq, geom, machineWidth, wEq, formulaEq]
    have Qreads : ∀ i : Fin (output.outputWord factor width).length, DecidesBitWithin qe
          (indexedReadRequest (formula.shape 2 width).wire i.val (formula.inputWord 2 width))
          ((output.outputWord factor width).get i) (allow source) := by
      rw [formulaEq, wEq, fEq, allowEq]
      exact Schubert.indexedOutputWord_readWithin qe (family (symbolic.shape 2 symbolicWidth).wire)
        (symbolic.shape 2 symbolicWidth).wire (symbolic.inputWord 2 symbolicWidth)
        (output.outputWord symbolicFactor symbolicWidth) R qConstant qPower depth gateWidth
        (queryRead _) litFit code
    have growIndex : N ^ indexPower ≤ N ^ power :=
      Nat.pow_le_pow_right Npos ((le_max_left _ _).trans (le_max_right _ _))
    have pickSize : selected.val.size ≤ N ^ indexPower := selectedSize
    have readSize : r.val.size ≤ N ^ indexPower := rootSize
    refine ⟨selected.val, r.val, numerator, pickSize.trans growIndex, readSize.trans growIndex,
      approx, ?_⟩
    intro request
    let input := encodeEndpointBit u v w chart m (start.val + 1) selected.val r.val request
    let A := endpointPrefixOracle (start.val + 1) table
    let header := pair (unaryList n) (pair L.bits [])
    let budget := endpointPackedFrameBudget qe roots b leafCost gp rp qPower qConstant rPower
      rConstant source
    let T := endpointRequestLength (endpointMachinePrecision b source)
      (endpointMachineNumeratorWidth b gp source)
    have sourceFit : source.length ≤ 150 * N ^ 4 := endpointSource_length_le hn hell u v w c m
    have inputBound : input.length ≤
        100 * N ^ 4 + 2 * (selected.val.size + r.val.size) + request.code.length :=
      endpointCompactInput_length_le hn hell u v w chart m startFits request
    have smallRun (short : request.code.length ≤ T) :
        op.PackedDecidesWithin A input (request.read numerator (μ + 2)) (N ^ clipPower) := by
      have work := frameFits N npos source sourceFit
      have reqBound := short.trans (digitFits N npos source sourceFit)
      have inputFit : input.length ≤ 100 * N ^ 4 + 4 * N ^ indexPower + N ^ digitPower := by
        omega
      have growth := endpointPackedGrowth (framePower := framePower) (digitPower := digitPower)
        (indexPower := indexPower) hn input.length budget inputFit work
      obtain ⟨mag, sign⟩ := rootRead D r
      have run := endpointProgram_shortRun qe roots b leafCost gp rp qPower qConstant rPower
        rConstant
        hn u v w chart table m (start.val + 1) startFits pivot hp (by omega) p lits out Dout output
        data bounds leafFits Qreads selected nonzero coeff r request short mag sign
      rw [← same]
      exact run.mono growth
    have sizeOK (short : request.code.length ≤ T) : input.length + 2 ≤ N ^ clipPower := by
      obtain ⟨word, last, first, _, length, _⟩ := smallRun short
      have h := length 0 (Nat.zero_le _)
      rw [first, pair_length] at h
      simpa [Nat.add_comm] using h
    have largeResult (long : T < request.code.length) :
        request.read numerator (μ + 2) = false := by
      rw [← same]
      exact endpointRequest_read_of_long numerator fitsNum request long
    have headerScale : N ≤ header.length := by
      have lenSize : L.size = ell + 1 := Nat.size_pow
      simp only [header, pair_length, unaryList, List.length_replicate, Nat.size_eq_bits_len,
        lenSize, List.length_nil]
      dsimp only [N]
      omega
    have limitEval : limit.eval header.length = header.length ^ clipPower + header.length + 2 := by
      simp [limit]
    have limitFit : N ^ clipPower ≤ limit.eval header.length := by
      rw [limitEval]
      exact (Nat.pow_le_pow_left headerScale _).trans (by omega)
    have physicalRun : physical.machine.decidesBitWithin A input (request.read numerator (μ + 2))
        (physical.workspacePolynomial.eval header.length) := by
      let tail := pair (fixedPermutationBits ![u, v, w]) (pair (tableChartCode chart)
        (pair (targetBinCode m) (pair (start.val + 1).bits (pair selected.val.bits
          (pair r.val.bits request.code)))))
      apply physical.decides_from_packed_polynomial op A (unaryList n) L.bits tail _
      · change header.length ≤ limit.eval header.length
        rw [limitEval]
        omega
      · intro fits
        by_cases short : request.code.length ≤ T
        · exact (smallRun short).mono limitFit
        · have rejectBoot : op.stepOnFalse.boot input = [false] := by
            dsimp only [op]
            rw [endpointProgram_boot]
            exact endpointProgramBoot_reject hn b gp u v w chart m (start.val + 1)
              selected.val r.val request (Nat.lt_of_not_ge short)
          rw [largeResult (Nat.lt_of_not_ge short)]
          exact ((op).packedDecides_of_rejectSeed A rejectBoot).mono fits
      · intro long
        apply largeResult
        by_contra! short
        exact (Nat.not_lt_of_ge ((sizeOK short).trans limitFit)) long
    have finalBound : physical.workspacePolynomial.eval header.length ≤ N ^ power := by
      have cost := workspaceFits N (by omega) header.length (endpointBootHeaderLength hn)
      have coefficient : budgetConstant ≤ N ^ budgetConstant :=
        Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left npos _)
      apply cost.trans
      rw [Nat.mul_comm]
      exact (Nat.mul_le_mul_left _ coefficient).trans ((by rw [← pow_add] :
        N ^ budgetPower * N ^ budgetConstant = N ^ (budgetPower + budgetConstant)).le.trans
        (Nat.pow_le_pow_right Npos ((le_max_right _ _).trans (le_max_right _ _))))
    refine ⟨⟨fun c hc => decisionWindow_mono (physicalRun.1 c hc) finalBound, physicalRun.2⟩, ?_⟩
    intro admissible
    have short : request.code.length ≤ T := by
      cases request with
      | sign => simp [T, DyadicBitRequest.code, endpointRequestLength]
      | digit pos =>
        have good : 0 ≤ pos ∧ pos ≤ μ := admissible
        have within : pos ≤ endpointMachinePrecision b source := by rw [same]; exact good.2
        exact endpointRequestLength_of_nonnegative good.1 within _
    exact (smallRun short).mono (Nat.pow_le_pow_right Npos (le_max_left _ _))
  refine ⟨⟨_, physical.machine, all.mono (fun _ _ _ _ _ _ h => h.1)⟩,
    ⟨op, boot, no, yes, indexFP, resume, requestFP, all.mono (fun _ _ _ _ _ _ h => h.2)⟩⟩

/-- Lemma 6.27. The deterministic membership machine reads the requested bit. -/
theorem conditionalEndpointBit (b : Polynomial ℕ) : EndpointBitSpecification b :=
  (conditionalEndpointBit_and_packed b).1

end Sandwich
