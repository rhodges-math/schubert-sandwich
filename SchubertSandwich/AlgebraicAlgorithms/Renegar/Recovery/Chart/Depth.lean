import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.DefaultDirectory
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Depth
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.GuardDepth
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.LayerClockResource

/-! # Unary depth of the complete guarded chart sign recovery -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- Preparing a recovery leaf adds the leaf-gather depth and three layers to the source. -/
theorem recoveryLeafSchedule_depth (S : LayerSchedule) (q D levels slots m wordStart : ℕ) :
    (recoveryLeafSchedule S q D levels slots m wordStart).depth =
      S.depth + (recoveryLeafGather q).depth + 3 := by
  change S.depth + (1 + ((recoveryLeafGather q).depth + (1 + 0))) + (1 + 0) = _
  omega

/-- Formatting a recovered chart adds `q * (2 * q + 9) + 2` layers. -/
theorem recoveryChartOutput_depth (S : LayerSchedule) (q capacity tests stride start : ℕ) :
    (recoveryChartOutput S q capacity tests stride start).depth = S.depth + q * (2 * q + 9)
      + 2 := by
  change S.depth + (1 + (wordSumSchedule q).depth) + (1 + 0) = _
  rw [wordSumSchedule_depth]
  omega

/-- The only sequential chart passes are the query bank, the leaf pass, the merge levels and the
output count. -/
theorem augmentedSparseRecoveryChart_depth_le (S : LayerSchedule)
    (m n d q t c levels slots rowStart chart : ℕ) :
    let F := augmentedSturmChartWordFrame S m n d q t rowStart chart
    (augmentedSparseRecoveryChart S m n d q t c levels slots rowStart chart).depth ≤
      F.depth + (recoveryLeafGather q).depth + q * (2 * q + 9) + 6 +
        levels * (10 * levels + q * (2 * q + 9) + c + 3 * t + 57 +
          (signTableCompression q (slots * slots) 0 0).depth) := by
  intro F
  let tests := sparseProjectionTestCount m n d
  let D := sampleFactorBound n d
  let A := recoveryLeafSchedule F q D levels slots tests 0
  let N := recoveryVariableNetwork q slots F.width t c tests D 0 levels
  let root := recoveryVariableChartRoot F q t c tests D levels slots 0
  let stride := 2 ^ levels * 2 + 1
  change (recoveryChartOutput root q slots tests stride 0).depth ≤ _
  rw [recoveryChartOutput_depth]
  change A.depth + (1 + N.depth) + q * (2 * q + 9) + 2 ≤ _
  unfold A
  rw [recoveryLeafSchedule_depth]
  have h := recoveryVariableNetwork_depth_le q slots F.width t c tests D 0 levels
  change N.depth ≤ _ at h
  omega

/-- The depth of an augmented chart recovery is computable in unary from the unary source clock and
compact chart parameters. -/
theorem recoveryAugmentedChartDepth_unary {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    (hDepth : UnaryFn fun x => (S x).depth)
    {m n d base chart : List Bool → ℕ} (hm : DirectoryNat m) (hn : UnaryFn n) (hd : DirectoryNat d)
    (hBase : DirectoryNat base) (hChart : DirectoryNat chart) :
    UnaryFn (fun x => (recoveryAugmentedChart (S x) (m x) (n x) (d x) (base x) (chart
      x)).depth) := by
  let nc := UnaryFn.const
  let c := DirectoryNat.constant
  let bound := DirectoryNat.sampleFactorBound_field hn hd
  let slots := (c 3).max bound
  let q := recoveryWordExponent_unary slots (DirectoryNat.ofUnary slots.size_unary)
  let t := augmentedSturmChartQueryExponent_unary hm hn hd
  have tests : DirectoryNat (fun x => sparseProjectionTestCount (m x) (n x) (d x)) :=
    ((bound.add (c 1)).add (hm.add (c 2))).congr fun x => (samplingSparseTestOrdinal_size _
      _ _).symm
  let levels := tests.size_unary
  let width := ((c 2).mul tests).size_unary
  let sum := q.mul (((nc 2).mul q).add (nc 9))
  let merge := signTableCompressionDepth_unary (wp := fun _ => 0) (wq := fun _ => 0) q
    (slots.mul slots)
  let leaf := flaggedPayloadGatherDepth_unary (width := fun _ => 3)
    (signCramerDepth_unary q (c 3)) q
  let guarded := augmentedSturmChartWordFrameDepth_unary (m := m) (q := fun x =>
    recoveryChartWordExponent (n x) (d x))
    (t := fun x => augmentedSturmChartQueryExponent (m x) (n x) (d x)) (rowStart := base)
      (chart := chart)
    hDepth hn hd
  let round := (((((nc 10).mul levels).add sum).add width).add ((nc 3).mul t)).add
    (nc 57) |>.add merge
  let clock := (((guarded.add leaf).add sum).add (nc 6)).add (levels.mul round)
  exact (recoveryAugmentedChart_directory hS hm hn hd hBase hChart).depth_unary_of_bound clock
    (fun x => augmentedSparseRecoveryChart_depth_le (S x) (m x) (n x) (d x) _ _ _ _ _ (base x)
      (chart x))

end RelativizedClasses
