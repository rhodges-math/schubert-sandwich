import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Chart.CapacityDirectory
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Projection.Resources
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Chart.BankRead
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Truth.RowsResources
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Acceptance
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.AcceptedPayload

/-! # Physical stages of the terminal derivative chart -/

namespace RelativizedClasses

open PolynomialSystems Complexity

/-- Stores the workspace and clock for each terminal projection, chart recovery and truth stage. -/
structure RenegarTerminalBudget where
  /-- The workspace bound for the terminal projection. -/
  projectionWorkspace : ℕ
  /-- The clock bound for the terminal projection. -/
  projectionClock : ℕ
  /-- The workspace bound for sign chart recovery. -/
  chartWorkspace : ℕ
  /-- The clock bound for sign chart recovery. -/
  chartClock : ℕ
  /-- The workspace bound for terminal truth evaluation. -/
  truthWorkspace : ℕ
  /-- The clock bound for terminal truth evaluation. -/
  truthClock : ℕ

/-- Locate the recovered chart bank after the acceptance masks and truth rows. -/
abbrev renegarTerminalChartOrigin (q tests d : ℕ) : ℕ :=
  3 * 2 ^ q + samplingTruthFoldRowCount tests 1 d (recoveryChartSlots 1 d)

/-- Locate the carried polynomial bank after the recovered rows and projected sign profile. -/
abbrev renegarTerminalPolynomialOrigin (tests d : ℕ) : ℕ :=
  qeRecoveredChartBankWidth tests 1 d + (1 + 2 * qeFreeProjectionCount tests d)

/-- Project the free derivative tests and produce their sign frame at the prescribed precision. -/
noncomputable abbrev renegarTerminalProjection (A : LayerSchedule)
    (limit stage : ℕ) (shape : RealQEShape) (budget : RenegarTerminalBudget) : LayerSchedule :=
  let p := renegarAugmentedParameters (limit + 1) shape stage
  let t := renegarBlockScale shape
  qeFreeProjectedSignFrame A (renegarSturmWordExponent (limit + 1) shape) p.tests p.degree
    p.evenDegree
    (renegarSturmRadix (limit + 1) shape) t (freeChartShapeSize t stage)
    (freeChartWeight p.weight p.degree) budget.projectionWorkspace budget.projectionClock

/-- Recover the usable sign rows of all terminal derivative charts. -/
noncomputable abbrev renegarTerminalCharts (A : LayerSchedule)
    (limit stage : ℕ) (shape : RealQEShape) (budget : RenegarTerminalBudget) : LayerSchedule :=
  let p := renegarAugmentedParameters (limit + 1) shape stage
  qeRecoveredChartBank (renegarTerminalProjection A limit stage shape budget) p.freeChartTestCount
    1 p.evenDegree 0 budget.chartWorkspace budget.chartClock

/-- Bound the workspace and depth of every terminal projection, recovery and truth arm. -/
def RenegarTerminalFits (A previous : LayerSchedule) (limit stage : ℕ)
    (shape : RealQEShape) (budget : RenegarTerminalBudget) : Prop :=
  let p := renegarAugmentedParameters (limit + 1) shape stage
  let q := renegarSturmWordExponent (limit + 1) shape
  let base := renegarSturmRadix (limit + 1) shape
  let t := renegarBlockScale shape
  let d := p.evenDegree
  let tests := p.freeChartTestCount
  let Q := renegarTerminalProjection A limit stage shape budget
  let R := renegarTerminalCharts A limit stage shape budget
  let poly := renegarTerminalPolynomialOrigin tests d
  let metadataBase := poly + p.tests * (2 ^ q * 2 ^ q)
  (∀ i < max 1 (qeFreeProjectionCount tests d),
    let W := qeFreeProjectionColumnWorker A q p.tests p.degree d base t (freeChartShapeSize t stage)
      (freeChartWeight p.weight p.degree) i
    W.width ≤ budget.projectionWorkspace ∧ W.depth ≤ budget.projectionClock) ∧
  (∀ i < max 1 (samplingShapeOrdinal tests 1 d).size,
    let W := qeRecoveredChartWorker (bitSource Q.width) tests 1 d 0 i
    W.width ≤ budget.chartWorkspace ∧ W.depth ≤ budget.chartClock) ∧
  (∀ i < max 1 (samplingTruthFoldRowCount tests 1 d (recoveryChartSlots 1 d)),
    let W := qeFreeTruthChild (bitSource R.width) previous p.tests p.degree d metadataBase i
      (renegarImportRetained shape)
    W.width ≤ budget.truthWorkspace ∧ W.depth ≤ budget.truthClock)

/-- Evaluate the recovered chart's truth rows and encode the stable accepted output. -/
noncomputable def qeFreeTerminalOutput (R previous : LayerSchedule)
    (q m D d factor width poly kept workspace clock : ℕ) : LayerSchedule :=
  let tests := m * (D + 1)
  let metadataBase := poly + m * (2 ^ q * 2 ^ q)
  let U := qeFreeTruthRows R previous m D d metadataBase kept workspace clock
  let A := qeFreeAcceptance U q tests d
  let origin := renegarTerminalChartOrigin q tests d
  qeFreeAcceptedOutput A q q m D d factor width origin
    (fun i => .copy (origin + poly + i)) AddressedGate.copy

/-- The free-state polynomials and Boolean circuit are read by the final chart
with the same literal tape as the quantified prefix. -/
noncomputable def renegarTerminalSchedule (A previous : LayerSchedule)
    (limit stage : ℕ) (shape : RealQEShape) (budget : RenegarTerminalBudget) : LayerSchedule :=
  let p := renegarAugmentedParameters (limit + 1) shape stage
  let q := renegarSturmWordExponent (limit + 1) shape
  let tests := p.freeChartTestCount
  let d := p.evenDegree
  let factor := freeChartOutputFactor limit shape
  let poly := renegarTerminalPolynomialOrigin tests d
  let kept := renegarImportRetained shape
  let R := renegarTerminalCharts A limit stage shape budget
  qeFreeTerminalOutput R previous q p.tests p.degree d factor shape.coefficientWidth poly kept
    budget.truthWorkspace budget.truthClock

/-- The terminal schedule keeps the original coefficient schedule's literal count. -/
theorem renegarTerminalSchedule_literalCount (A previous : LayerSchedule)
    (limit stage : ℕ) (shape : RealQEShape) (budget : RenegarTerminalBudget) :
    (renegarTerminalSchedule A previous limit stage shape budget).literalCount
      = A.literalCount := by
  have route (S T : LayerSchedule) (gate : ℕ → AddressedGate) :
      (S.routeInto T gate).literalCount = S.literalCount := rfl
  simp only [renegarTerminalSchedule, qeFreeTerminalOutput, qeFreeAcceptedOutput, qeAcceptedOutput,
    qeFreeOutputPort,
    qeDNFOutputSchedule, qeCoefficientBankSchedule, qeFreeDerivativeBank, qeCompactSignFrame,
    qeFreeAcceptance, qeFinalAcceptedFrame, qeFreeTruthRows, qeTruthRowFrame, qeProjectionFrame,
    renegarTerminalCharts, qeRecoveredChartBank, renegarTerminalProjection,
      qeFreeProjectedSignFrame,
    qeFreeProjectionSignBank, qeFreeProjectionFrame, qeFreeChartInputSchedule, route]

end RelativizedClasses
