import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Frame
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Truth.Read
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Chart.Ports
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Geometry.PrefixRead

/-! # The output tape of the terminal free chart -/

namespace RelativizedClasses

open PolynomialSystems

private theorem freeCoefficientPrefix {q base m : ℕ} (g : Fin m → MvPolynomial (Fin 1) ℤ)
    (read : ℕ → Bool)
    (h : SamplingLiftCoefficientReader q read (fun i => radixPolynomial base (g i)))
    (i : Fin m) (j : Fin (qeFreeOutputWordWidth q)) :
    read (i.val * qeFreeOutputWordWidth q + j.val) = qeFreeOutputCoefficientBits q
      (freeCoordinatePolynomial (g i)) j := by
  have hG : (fun i => radixPolynomial base (g i)) = fun i => freeCoordinatePolynomial (g i) :=
    funext (fun i => radixPolynomial_uniqueAlgEquiv base (g i))
  rw [hG] at h
  obtain ⟨a, b, ha⟩ := exists_block_address j
  have hj : j = polynomialPrefixAddress a b := Fin.ext ha
  rw [qeFreeOutputCoefficientBits, hj, polynomialPrefixBits_at, Polynomial.coeff_map]
  exact h i a b

/-- Read a bounded equivalent output word from a prefix with no remaining blocks. -/
theorem RenegarPrefixRead.terminal {formula : RealQEFormula} {degree width : ℕ}
    {A previous : LayerSchedule} (limit stage : ℕ) (within : stage ≤ limit)
    (budget : RenegarTerminalBudget) (S : BlockState []) :
    let shape := formula.shape degree width
    let p := renegarAugmentedParameters (limit + 1) shape stage
    let q := renegarSturmWordExponent (limit + 1) shape
    let base := renegarSturmRadix (limit + 1) shape
    let kept := renegarImportRetained shape
    let F := renegarTerminalSchedule A previous limit stage shape budget
    let args (i : Fin F.literalCount) := ((formula.inputWord degree width)[i.val]?).getD false
    RenegarPrefixRead formula degree width q base A previous p S →
    RenegarTerminalFits A previous limit stage shape budget →
    S.tests * qeFreeOutputWordWidth q + kept ≤ A.width →
    previous.literalCount = 1 + 2 * S.tests + kept →
    previous.resultCount = 1 →
    ∃ output : RealQEOutput,
      output.Represents formula ∧
      RenegarOutputBounds output (freeChartOutputFactor limit shape) width ∧
      List.ofFn (F.circuit.eval args) = output.outputWord (freeChartOutputFactor limit shape)
        width := by
  intro shape p q base kept F args h hFits hLayout hLiteral hResult
  let t := renegarBlockScale shape
  let tests := S.tests * (p.degree + 1)
  let d := p.evenDegree
  let poly := renegarTerminalPolynomialOrigin tests d
  let Q := qeFreeProjectedSignFrame A q S.tests p.degree d base t (freeChartShapeSize t stage)
    (freeChartWeight p.weight p.degree) budget.projectionWorkspace budget.projectionClock
  let R := qeRecoveredChartBank Q tests 1 d 0 budget.chartWorkspace budget.chartClock
  let literal (i : ℕ) := ((formula.inputWord degree width)[i]?).getD false
  let input (i : Fin R.literalCount) := literal i.val
  have hTests : p.tests = S.tests := h.describes.tests_eq
  obtain ⟨hW, hC, hT⟩ := hFits
  have hTests' : (renegarAugmentedParameters (limit + 1) shape stage).tests = S.tests := hTests
  dsimp only at hW hC hT
  simp only [renegarTerminalCharts, renegarTerminalProjection,
    RenegarBlockParameters.freeChartTestCount,
    hTests'] at hW hC hT
  have hInput : SamplingLiftCoefficientReader q (A.contents (fun i => literal i.val) A.depth)
      (fun i => radixPolynomial base (S.polynomial i)) := h.coefficients
  have charts := renegarTerminalChartPorts (A := A) limit stage shape within budget S h.describes
    literal hInput
  dsimp only at charts
  have hChartCount : (samplingShapeOrdinal (p.tests * (p.degree + 1)) 1 d).size =
      (samplingShapeOrdinal tests 1 d).size :=
    congrArg (fun m => (samplingShapeOrdinal (m * (p.degree + 1)) 1 d).size) hTests
  obtain ⟨hRows, hKeep⟩ := charts hW fun i hi =>
    hC i (by rw [hChartCount]; exact hi)
  have hMeta (i : Fin kept) :
      R.contents input R.depth (poly + S.tests * qeFreeOutputWordWidth q + i.val)
        = renegarRetainedBits formula degree width i := by
    let j : Fin A.width := ⟨S.tests * qeFreeOutputWordWidth q + i.val, (Nat.add_lt_add_left i.isLt
      _).trans_le hLayout⟩
    rw [Nat.add_assoc]
    exact (hKeep j).trans (h.retained i)
  have hPoly (i : Fin S.tests) (j : Fin (qeFreeOutputWordWidth q)) :
      R.contents input R.depth (poly + (i.val * qeFreeOutputWordWidth q + j.val)) =
        qeFreeOutputCoefficientBits q (freeCoordinatePolynomial (S.polynomial i)) j := by
    let k : Fin A.width := ⟨i.val * qeFreeOutputWordWidth q + j.val, (block_address_lt i j).trans_le
      ((Nat.le_add_right _ kept).trans hLayout)⟩
    have hFree := freeCoefficientPrefix (q := q) (base := base) S.polynomial
      (A.contents (fun j => literal j.val) A.depth) hInput i j
    exact (hKeep k).trans hFree
  dsimp only [q, input] at hPoly
  have finalRead := renegarTerminalTruthRead
    (R := R) (previous := previous) (poly := poly) (kept := kept)
    (workspace := budget.truthWorkspace) (clock := budget.truthClock)
    limit stage shape within S h.describes literal
    (renegarRetainedBits formula degree width) hLiteral hResult h.signs
  dsimp only at finalRead
  have finalRows := finalRead hRows
  have finalMeta := finalRows hMeta
  have finalCoef := finalMeta hPoly
  obtain ⟨output, hMeaning, hBounds, hEval⟩ := finalCoef (fun i hi => hT i hi)
  let Out := qeFreeTerminalOutput R previous q S.tests p.degree d (freeChartOutputFactor
    limit shape)
    shape.coefficientWidth poly kept budget.truthWorkspace budget.truthClock
  have hSchedule : F = Out := by
    change renegarTerminalSchedule A previous limit stage shape budget = Out
    simp only [Out, R, Q, poly, tests, d, t, p, q, base, kept,
      renegarTerminalSchedule, renegarTerminalCharts, renegarTerminalProjection,
      RenegarBlockParameters.freeChartTestCount, hTests']
  let encode (T : LayerSchedule) := List.ofFn (n := T.resultCount)
    (T.circuit.eval (fun i : Fin T.literalCount => literal i.val))
  have hTransfer : encode F = encode Out := congrArg encode hSchedule
  have hEncoded : encode Out = output.outputWord (freeChartOutputFactor limit shape)
    shape.coefficientWidth := by
    dsimp only [encode, Out, d, p, q]
    exact hEval
  refine ⟨output, fun x => (hMeaning x).trans (h.meaning x).to_iff, hBounds, ?_⟩
  change encode F = output.outputWord (freeChartOutputFactor limit shape) shape.coefficientWidth
  exact hTransfer.trans hEncoded

end RelativizedClasses
