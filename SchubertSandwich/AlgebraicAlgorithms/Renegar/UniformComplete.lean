import SchubertSandwich.AlgebraicAlgorithms.Renegar.Geometry.PrefixNext
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Directory
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Read
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.UniformCompletePacket
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Output.PacketResources
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Geometry.ExpandedUniform

/-! # Log-space uniform real quantifier elimination

For a fixed block count, the circuit projects the quantified blocks and
writes a univariate Boolean combination of sign tests.

## References

* J. Renegar, *On the computational complexity and geometry of the first-order
  theory of the reals*, Journal of Symbolic Computation **13** (1992),
  Part I, p. 258 and Theorem 1.2, and Part III.
-/

namespace Schubert

open PolynomialSystems RelativizedClasses

private structure CanonicalRenegarQuery (limit : ℕ) where
  formula : RealQEFormula
  degree : ℕ
  width : ℕ
  blocks : formula.blocks.length ≤ limit

private theorem renegarTerminalCanonical_correct (limit : ℕ) (P : RenegarPrefixSchedule
    (limit + 1) limit)
    (budget : List Bool → RenegarTerminalBudget)
    (hBudget : ∀ x, RenegarTerminalFits (P.coefficients x) (P.predicate x) limit limit
      (qeExpandedShape (limit + 1) x) (budget x))
    (formula : RealQEFormula) (degree width : ℕ) (hBlocks : formula.blocks.length ≤ limit)
    (hFits : formula.Fits degree width) :
    let s := formula.shape degree width
    let x := qeExpandedShapeWord (limit + 1) s.wire
    let G := renegarTerminalSchedule (P.coefficients x) (P.predicate x) limit limit s (budget x)
    let literals := formula.inputWord degree width
    let factor := freeChartOutputFactor limit s
    ∃ (output : RealQEOutput) (lengthEq : literals.length = G.literalCount),
      output.Represents formula ∧ RenegarOutputBounds output factor width ∧
      List.ofFn (n := G.resultCount)
        (G.circuit.eval (fun j : Fin G.literalCount => literals.get (Fin.cast lengthEq.symm j))) =
        output.outputWord factor width := by
  intro s x G literals factor
  let A := P.coefficients x
  let previous := P.predicate x
  let q := renegarSturmWordExponent (limit + 1) s
  let kept := renegarImportRetained s
  have hShape : qeExpandedShape (limit + 1) x = s :=
    qeExpandedShape_code (limit + 1) s (hBlocks.trans (Nat.le_succ _))
  obtain ⟨U, hU⟩ := P.reads formula degree width (hBlocks.trans (Nat.le_succ _)) hFits
  have hEnd : renegarRemainingBlocks s limit = [] := by
    have hs : s.blocks.length ≤ limit := hBlocks
    simp only [renegarRemainingBlocks, Nat.sub_eq_zero_of_le hs, List.take_zero]
  let S : BlockState [] := hEnd ▸ U
  have hs := hU.cast hEnd
  have hLiteral : previous.literalCount = 1 + 2 * S.tests + kept := by
    have hL : previous.literalCount = 1 + 2 *
        (renegarAugmentedParameters (limit + 1) (qeExpandedShape (limit + 1) x) limit).tests +
          renegarImportRetained (qeExpandedShape (limit + 1) x) := P.predicateLiterals x
    rw [hShape, hs.describes.tests_eq] at hL
    exact hL
  have hWidth : S.tests * (2 ^ q * 2 ^ q) + kept ≤ A.width := by
    let ex := renegarSturmWordExponent (limit + 1) (qeExpandedShape (limit + 1) x)
    have hL : A.resultCount =
        (renegarAugmentedParameters (limit + 1) (qeExpandedShape (limit + 1) x) limit).tests *
          (2 ^ ex * 2 ^ ex) + renegarImportRetained (qeExpandedShape (limit + 1) x) :=
            P.coefficientResult x
    dsimp only [ex] at hL
    rw [hShape, hs.describes.tests_eq] at hL
    have hResult : A.resultCount = S.tests * (2 ^ q * 2 ^ q) + kept := hL
    exact hResult ▸ A.resultCount_le
  have hBudget' : RenegarTerminalFits A previous limit limit s (budget x) := by
    have hAt : RenegarTerminalFits A previous limit limit (qeExpandedShape (limit + 1) x)
      (budget x) :=
      hBudget x
    rw [hShape] at hAt
    exact hAt
  obtain ⟨output, hOutput, hBounds, hEval⟩ := RenegarPrefixRead.terminal (formula := formula)
    (degree := degree) (width := width) (A := A) (previous := previous)
    limit limit le_rfl (budget x) S hs hBudget' hWidth hLiteral (P.predicateResult x)
  have hLength : literals.length = G.literalCount := by
    have hL : A.literalCount = (qeExpandedShape (limit + 1) x).literalLength :=
      P.coefficientLiterals x
    rw [hShape] at hL
    have hTerminal : G.literalCount = A.literalCount :=
      renegarTerminalSchedule_literalCount A previous limit limit s (budget x)
    exact ((formula.inputWord_length_literalLength degree width).trans hL.symm).trans hTerminal.symm
  let read (i : Fin G.literalCount) := (literals[i.val]?).getD false
  let evaluate (input : Fin G.literalCount → Bool) := List.ofFn (n := G.resultCount)
    (G.circuit.eval input)
  have hEncoded : evaluate read = output.outputWord factor width := by
    dsimp only [evaluate, read, G, s, x, A, previous, literals, factor] at hEval ⊢
    exact hEval
  have hInput : (fun j : Fin G.literalCount => literals.get (Fin.cast hLength.symm j)) = read :=
    renegarCanonicalLiteralRead literals hLength
  refine ⟨output, hLength, hOutput, hBounds, ?_⟩
  exact (congrArg evaluate hInput).trans hEncoded

/-- Quantifier blocks, final derivative signs and the original input tape form one
bounded parallel circuit with a log-space directory on the compact input shape. -/
theorem renegarUniformQuantifierElimination : RenegarUniformQuantifierElimination := by
  apply renegarUniform_of_expandedDirectories
  intro limit
  obtain ⟨P⟩ := renegarPrefixSchedule_exists (limit + 1) limit (Nat.le_succ _)
  obtain ⟨budget, hDir, hDepth, hBudget⟩ := renegarTerminal_uniform
    P.coefficientDirectory P.predicateDirectory P.coefficientDepth P.predicateDepth limit
      limit le_rfl
  let family x := renegarTerminalSchedule (P.coefficients x) (P.predicate x) limit limit
    (qeExpandedShape (limit + 1) x) (budget x)
  let packet (data : CanonicalRenegarQuery limit) :=
    qeExpandedShapeWord limit (data.formula.shape data.degree data.width).wire
  let resource (data : CanonicalRenegarQuery limit) :=
    data.formula.geometrySize data.degree + (data.width + 2).size + 2
  obtain ⟨power, hPower⟩ := LayerDirectory.resource_of_packetLength (family := family) hDir hDepth
    packet resource (2 * (6 * limit + 20) + 2) (fun _ => Nat.le_add_left _ _)
    (fun data => renegarCanonicalPacket_length data.formula data.degree data.width limit
      data.blocks)
  refine ⟨freeChartOutputPower limit, power, family, hDir, ?_⟩
  intro formula degree width hBlocks hFits raw F geometry r factor literals
  let data : CanonicalRenegarQuery limit := ⟨formula, degree, width, hBlocks⟩
  let s := formula.shape degree width
  let x := qeExpandedShapeWord (limit + 1) raw
  let G := renegarTerminalSchedule (P.coefficients x) (P.predicate x) limit limit s (budget x)
  have hShape : qeExpandedShape (limit + 1) x = s :=
    qeExpandedShape_code (limit + 1) s (hBlocks.trans (Nat.le_succ _))
  have hPacket : packet data = x := renegarCanonicalPacket_succ limit s hBlocks
  have hSchedule : family (packet data) = G := by
    rw [hPacket]
    change renegarTerminalSchedule (P.coefficients x) (P.predicate x) limit limit
      (qeExpandedShape (limit + 1) x) (budget x) = G
    rw [hShape]
  have hStage : F = G.circuit := congrArg LayerSchedule.circuit hSchedule
  refine ⟨(hPower data).1, (hPower data).2, ?_⟩
  rw [hStage]
  have canonical := renegarTerminalCanonical_correct limit P budget hBudget formula degree
    width hBlocks hFits
  dsimp only [s, x, raw, G, literals] at canonical ⊢
  exact canonical

end Schubert
