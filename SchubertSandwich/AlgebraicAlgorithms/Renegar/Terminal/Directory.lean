import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Frame
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Chart.CapacityDirectory
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Chart.CapacityInterpolation
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Output.Resources
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Projection.Stage

/-! # Compact routing and exact unary depth of the terminal free-variable circuit -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- Compute the starting address of the carried terminal charts from compact dimensions. -/
theorem renegarTerminalChartOrigin_directory {q tests d : List Bool → ℕ}
    (hq : UnaryFn q) (hm : DirectoryNat tests) (hd : DirectoryNat d) :
    DirectoryNat (fun x => renegarTerminalChartOrigin (q x) (tests x) (d x)) :=
  ((DirectoryNat.constant 3).mul (DirectoryNat.twoPow hq)).add (freeChartRootRows_field hm hd)

/-- Compute the polynomial bank's starting address from the test and degree fields. -/
theorem renegarTerminalPolyOrigin_directory {tests d : List Bool → ℕ}
    (hm : DirectoryNat tests) (hd : DirectoryNat d) :
    DirectoryNat (fun x => renegarTerminalPolynomialOrigin (tests x) (d x)) :=
  (qeRecoveredChartBankWidth_directory hm (.const 1) hd).add
    ((DirectoryNat.constant 1).add ((DirectoryNat.constant 2).mul (qeFreeProjectionCount_directory
      hm hd)))

private theorem renegarTerminalOutput_uniform {U : List Bool → LayerSchedule}
    (hU : LayerDirectory U) (hUT : UnaryFn (fun x => (U x).depth))
    {q m D d factor inputWidth : List Bool → ℕ} (hq : UnaryFn q) (hm : DirectoryNat m)
    (hD : DirectoryNat D) (hd : DirectoryNat d) (hFactor : DirectoryNat factor)
    (hInputWidth : DirectoryNat inputWidth) :
    let tests x := m x * (D x + 1)
    let H x := qeFreeAcceptance (U x) (q x) (tests x) (d x)
    let origin x := renegarTerminalChartOrigin (q x) (tests x) (d x)
    let polynomials x (i : ℕ) : AddressedGate :=
      .copy (origin x + renegarTerminalPolynomialOrigin (tests x) (d x) + i)
    let F x := qeFreeAcceptedOutput (H x) (q x) (q x) (m x) (D x) (d x)
      (factor x) (inputWidth x) (origin x) (polynomials x) AddressedGate.copy
    LayerDirectory F ∧ UnaryFn (fun x => (F x).depth) := by
  intro tests H origin polynomials F
  let hTests := hm.mul (hD.add (.constant 1))
  let hCount := freeChartRootRows_field hTests hd
  let orders := (DirectoryNat.sampleFactorBound_field (.const 1) hd).add (.constant 1)
  let profile := orders.add (hTests.add (.constant 2))
  let stride := (DirectoryNat.constant 1).add ((DirectoryNat.constant 2).mul profile)
  let denominator := (DirectoryNat.constant 2).add
    ((DirectoryNat.constant 2).mul (orders.add (.constant 1)))
  have hH : LayerDirectory H := qeFinalAcceptedFrame_directory hU hq hCount hCount stride
    denominator
  have hHT : UnaryFn (fun x => (H x).depth) := by
    apply (hUT.add (.const 3)).of_eq
    intro x
    exact (qeFinalAcceptedFrame_depth (U x) (q x) _ _ _ _).symm
  let hOrigin := renegarTerminalChartOrigin_directory hq hTests hd
  let hPoly := hOrigin.add (renegarTerminalPolyOrigin_directory hTests hd)
  refine ⟨qeFreeAcceptedOutput_directory hH hq hq hm hD hd hFactor hInputWidth hOrigin
    (fun hf _ hi => .copy ((hPoly.comp hf).add hi)) (fun _ _ hi => .copy hi), ?_⟩
  exact qeAcceptedOutput_depth_unary (source := H) (polys := m) (degree := D)
    (factor := factor) (inputWidth := inputWidth) hHT hq hq

/-- Select the three synchronized banks and certify the full final circuit. -/
theorem renegarTerminal_uniform {A previous : List Bool → LayerSchedule}
    (hA : LayerDirectory A) (hPrev : LayerDirectory previous)
    (hAT : UnaryFn (fun x => (A x).depth)) (hPT : UnaryFn (fun x => (previous x).depth))
    (limit stage : ℕ) (within : stage ≤ limit) :
    ∃ budget : List Bool → RenegarTerminalBudget,
      let shape := qeExpandedShape (limit + 1)
      let F x := renegarTerminalSchedule (A x) (previous x) limit stage (shape x) (budget x)
      LayerDirectory F ∧ UnaryFn (fun x => (F x).depth) ∧
        ∀ x, RenegarTerminalFits (A x) (previous x) limit stage (shape x) (budget x) := by
  let hp := renegarAugmentedParameters_directory (limit + 1) stage
  let hm := hp.1
  let hD := hp.2.1
  let hd := hp.evenDegree
  let hTests := hp.freeChartTestCount
  let hWeight := hp.freeChartWeight
  let hq := qeExpandedSturmWordExponent_unary (limit + 1)
  let hBase := qeExpandedSturmRadix_field (limit + 1)
  let hScale := qeExpandedBlockScale_unary (limit + 1)
  let hSize := freeChartShapeSize_unary hScale stage
  obtain ⟨pw, pt, _, _, hQ, hQT, hProjection⟩ := qeFreeProjectedSignFrame_uniform hA hAT hq hm hD hd
    hBase hScale hSize hWeight (fun x => (renegarFreeChart_capacity limit stage (qeExpandedShape
      (limit + 1) x) within).moment)
  obtain ⟨cw, ct, _, _, hR, hRT, hCharts⟩ := qeRecoveredChartBank_uniform hQ hQT hTests
    (.const 1) hd (.constant 0)
  let N := DirectoryNat.twoPow hq
  let hMeta := (renegarTerminalPolyOrigin_directory hTests hd).add (hm.mul (N.mul N))
  let hKept := qeExpandedRetained_directory (limit + 1)
  obtain ⟨tw, tt, hU, hUT, hTruth⟩ := qeFreeTruthRows_uniform hR hPrev hRT hPT hm hD hd hMeta hKept
  let hFactor := freeChartOutputFactor_field hScale limit
  let hInputWidth := qeExpandedWidth_directory (limit + 1)
  obtain ⟨hOut, hOutT⟩ := renegarTerminalOutput_uniform hU hUT hq hm hD hd hFactor hInputWidth
  dsimp only at hOut hOutT hProjection hCharts hTruth
  let budget x : RenegarTerminalBudget := ⟨pw x, pt x, cw x, ct x, tw x, tt x⟩
  refine ⟨budget, ?_, ?_, ?_⟩
  · dsimp only [budget, renegarTerminalSchedule, qeFreeTerminalOutput, renegarTerminalCharts,
      renegarTerminalProjection]
    exact hOut
  · dsimp only [budget, renegarTerminalSchedule, qeFreeTerminalOutput, renegarTerminalCharts,
      renegarTerminalProjection]
    exact hOutT
  · intro x
    dsimp only [budget, RenegarTerminalFits, renegarTerminalCharts, renegarTerminalProjection]
    exact ⟨hProjection x, hCharts x, hTruth x⟩

end RelativizedClasses
