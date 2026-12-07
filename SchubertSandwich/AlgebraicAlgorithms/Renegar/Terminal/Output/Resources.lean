import SchubertSandwich.AlgebraicAlgorithms.Renegar.Output.AcceptedOutput
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.SignGatherSize
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Bounds.Depth
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.UnaryDepth

/-! # Exact unary clock for the retained one-variable output bank -/

namespace RelativizedClasses

open Complexity

private theorem compactSignFrame_depth (source : LayerSchedule) (rows atoms : ℕ)
    (flags payload : ℕ → AddressedGate) :
    (qeCompactSignFrame source rows atoms flags payload).depth =
      source.depth + (rows + 1) * (2 * rows + 9) := by
  change source.depth + (1 + (0 + (1 + (rankMatchingSchedule rows).depth) +
    (1 + rows) + (1 + 0))) = _
  rw [rankMatchingSchedule_depth, Nat.add_mul, Nat.one_mul]
  omega

private theorem outputSignedMagnitude_depth (q : ℕ) :
    (signedMagnitudeSchedule q).depth = 2 * q + 15 := by
  change 0 + (1 + (wordSubtractSchedule q).depth) + (1 + 3) = _
  rw [PolynomialSystems.Berkowitz.wordSubtractSchedule_depth]
  omega

private theorem qeFreeOutputPort_depth (source : LayerSchedule)
    (q polys degree rows factor inputWidth : ℕ) (base retain : ℕ → AddressedGate) :
    (qeFreeOutputPort source q polys degree rows factor inputWidth base retain).depth =
      source.depth + (parallelDerivativeSchedule q 0).depth + (2 * q + 19) := by
  let shape := qeFreeOutputShape q polys degree rows factor inputWidth
  let S := qeFreeDerivativeBank source q polys degree shape.rowLength base retain
  let route := qeDerivativeCoefficientGate q shape
  let carry (i : ℕ) := AddressedGate.copy ((qeFreeDerivativeFamily q polys degree).width + i)
  let B := qeCoefficientBankSchedule S q shape route carry
  have hS : S.depth = source.depth + (1 + (parallelDerivativeSchedule q 0).depth) := rfl
  have hB := (qeCoefficientBankSchedule_size S q shape route carry).2.2.1
  have hOut := (qeDNFOutputSchedule_size B shape).2.2.1
  change (qeDNFOutputSchedule B shape).depth = _
  calc
    _ = B.depth + 1 := hOut
    _ = _ := by
      change (qeCoefficientBankSchedule S q shape route carry).depth + 1 = _
      rw [hB, hS, outputSignedMagnitude_depth]
      omega

/-- Compaction is quadratic in the row exponent. All coefficient words and signs run in parallel. -/
theorem qeAcceptedOutput_depth (source : LayerSchedule)
    (q rowExponent polys degree factor inputWidth : ℕ) (polynomials flags payload : ℕ →
      AddressedGate) :
    (qeAcceptedOutput source q rowExponent polys degree factor inputWidth polynomials flags
      payload).depth =
      source.depth + (rowExponent + 1) * (2 * rowExponent + 9) +
        (parallelDerivativeSchedule q 0).depth + (2 * q + 19) := by
  let atoms := polys * (degree + 1)
  let worker := qeCompactSignWorker source.width rowExponent atoms flags payload
  let compact := qeCompactSignFrame source rowExponent atoms flags payload
  let base := fun i => ((polynomials i).restrict source.width).atOffset worker.width
  have h := qeFreeOutputPort_depth compact q polys degree (2 ^ rowExponent) factor inputWidth
    base AddressedGate.copy
  have hCompact : compact.depth = source.depth + (rowExponent + 1) * (2 * rowExponent + 9) :=
    compactSignFrame_depth source rowExponent atoms flags payload
  exact h.trans (congrArg (fun d => d + (parallelDerivativeSchedule q 0).depth + (2 * q +
    19)) hCompact)

private theorem outputDerivativeDepth_unary {q : List Bool → ℕ} (hq : UnaryFn q) :
    UnaryFn (fun x => (parallelDerivativeSchedule (q x) 0).depth) := by
  let source x := bitSource (2 ^ q x * 2 ^ q x)
  let route x := wordProductFactorRoute (q x) (derivativeFactorGate (q x) 0)
  have hSource : UnaryFn (fun x => (source x).depth) := UnaryFn.const 0
  exact (wordProductSumsDepth_unary hq hSource route).add ((UnaryFn.const 1).add (.const 0))

/-- The input clock and the two unary exponents determine the output clock exactly. -/
theorem qeAcceptedOutput_depth_unary {source : List Bool → LayerSchedule}
    (hSource : UnaryFn (fun x => (source x).depth))
    {q rowExponent polys degree factor inputWidth : List Bool → ℕ}
    (hq : UnaryFn q) (hRows : UnaryFn rowExponent)
    {polynomials flags payload : List Bool → ℕ → AddressedGate} :
    UnaryFn (fun x => (qeAcceptedOutput (source x) (q x) (rowExponent x)
      (polys x) (degree x) (factor x) (inputWidth x) (polynomials x) (flags x) (payload
        x)).depth) := by
  let c := UnaryFn.const
  let compact := (hRows.add (c 1)).mul (((c 2).mul hRows).add (c 9))
  let sign := ((c 2).mul hq).add (c 19)
  exact (((hSource.add compact).add (outputDerivativeDepth_unary hq)).add sign).of_eq fun x =>
    (qeAcceptedOutput_depth (source x) (q x) (rowExponent x) (polys x) (degree x)
      (factor x) (inputWidth x) (polynomials x) (flags x) (payload x)).symm

end RelativizedClasses
