import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Chart.Depth
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.DefaultDirectory
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Output.ProjectionFrame
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Projection.PrefixBank
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.AugmentedTruth.CircuitChartDir

/-! # Recover all chart rows from one projected sign profile -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- The rows of one chart occupy a contiguous packet following the count word. -/
abbrev qeRecoveredChartPacketWidth (m n d : ℕ) : ℕ :=
  recoveryChartSlots n d * samplingTruthFoldStride m n d

/-- Run one augmented chart recovery and gather its padded row packet. -/
noncomputable def qeRecoveredChartWorker (S : LayerSchedule) (m n d rowStart chart : ℕ)
    : LayerSchedule :=
  let U := recoveryAugmentedChart S m n d rowStart chart
  U.routeInto (bitSource (qeRecoveredChartPacketWidth m n d))
    (fun i => .copy (2 ^ recoveryChartWordExponent n d + i))

/-- Compute a chart recovery circuit's gates and output addresses from compact indices. -/
theorem qeRecoveredChartWorker_directory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {m n d rowStart chart : List Bool → ℕ} (hm : DirectoryNat m) (hn : UnaryFn n)
    (hd : DirectoryNat d) (hRow : DirectoryNat rowStart) (hChart : DirectoryNat chart) :
    LayerDirectory (fun x => qeRecoveredChartWorker (S x) (m x) (n x) (d x) (rowStart x)
      (chart x)) := by
  let factors := DirectoryNat.sampleFactorBound_field hn hd
  let slots := (DirectoryNat.constant 3).max factors
  let q := recoveryWordExponent_unary slots (DirectoryNat.ofUnary slots.size_unary)
  let tests := ((factors.add (.constant 1)).add (hm.add (.constant 2))).congr
    (fun x => (samplingSparseTestOrdinal_size (m x) (n x) (d x)).symm)
  let stride := (DirectoryNat.constant 1).add ((DirectoryNat.constant 2).mul tests)
  let hU := recoveryAugmentedChart_directory hS hm hn hd hRow hChart
  exact hU.routeInto (LayerDirectory.source (slots.mul stride))
    (fun hf _ hi => .copy (((DirectoryNat.twoPow q).comp hf).add hi))

/-- Compute the exact unary depth of the chart recovery circuit. -/
theorem qeRecoveredChartWorker_depth_unary {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    (hDepth : UnaryFn fun x => (S x).depth)
    {m n d rowStart chart : List Bool → ℕ} (hm : DirectoryNat m) (hn : UnaryFn n)
    (hd : DirectoryNat d) (hRow : DirectoryNat rowStart) (hChart : DirectoryNat chart) :
    UnaryFn (fun x => (qeRecoveredChartWorker (S x) (m x) (n x) (d x) (rowStart x)
      (chart x)).depth) :=
  (recoveryAugmentedChartDepth_unary hS hDepth hm hn hd hRow hChart).add (.const 1)

/-- Pack the charts in the fixed shape order and keep the input packet after them. -/
noncomputable def qeRecoveredChartBank (S : LayerSchedule) (m n d rowStart workspace clock : ℕ)
    : LayerSchedule :=
  let charts := (samplingShapeOrdinal m n d).size
  let packet := qeRecoveredChartPacketWidth m n d
  let B := projectionPrefixBank (bitSource S.width) charts packet workspace clock
    (qeRecoveredChartWorker (bitSource S.width) m n d rowStart)
  qeProjectionFrame S B (charts * packet) 0 S.width

/-- Combine the compact directories of all chart circuits and the retained source frame. -/
theorem qeRecoveredChartBank_directory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {m n d rowStart workspace clock : List Bool → ℕ} (hm : DirectoryNat m) (hn : UnaryFn n)
    (hd : DirectoryNat d) (hRow : DirectoryNat rowStart)
    (hWork : DirectoryNat workspace) (hClock : DirectoryNat clock) :
    LayerDirectory (fun x => qeRecoveredChartBank (S x) (m x) (n x) (d x) (rowStart x)
      (workspace x) (clock x)) := by
  let charts := DirectoryNat.samplingShapeOrdinal_size hm hn hd
  let factors := DirectoryNat.sampleFactorBound_field hn hd
  let slots := (DirectoryNat.constant 3).max factors
  let tests := ((factors.add (.constant 1)).add (hm.add (.constant 2))).congr
    (fun x => (samplingSparseTestOrdinal_size (m x) (n x) (d x)).symm)
  let packet := slots.mul ((DirectoryNat.constant 1).add ((DirectoryNat.constant 2).mul tests))
  let worker x := qeRecoveredChartWorker (bitSource (S x).width) (m x) (n x) (d x) (rowStart x)
  let B := projectionPrefixBank_directory (worker := worker) (LayerDirectory.source hS.width)
    charts packet hWork hClock (fun hf hi => qeRecoveredChartWorker_directory
      (LayerDirectory.source (hS.width.comp hf)) (hm.comp hf) (hn.comp hf) (hd.comp hf)
        (hRow.comp hf) hi)
  exact qeProjectionFrame_directory hS B (charts.mul packet) (.constant 0) hS.width

end RelativizedClasses
