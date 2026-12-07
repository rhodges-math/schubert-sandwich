import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.AugmentedGuardedTarskiFrame
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.SignGatherSize
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.UnaryDepth

/-! # Exact layer count for the guarded Sturm query bank -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private theorem sturmVariationDepth (q : ℕ) :
    (sturmVariationDifference q).depth = q * (4 * q + 25) + 2 * q + 12 := by
  have hAppend : (signSummaryAppendSchedule q).depth = 4 * q + 24 := by
    change 0 + (1 + 4) + (1 + (carryAdderSchedule q).depth) + (1 + (carryAdderSchedule q).depth) +
      (1 + 0) = _
    rw [carryAdder_depth]
    omega
  have hVariation : (signVariationSchedule q).depth = 1 + q * (4 * q + 25) := by
    change 0 + (1 + (0 + q * ((signSummaryAppendSchedule q).depth + 1))) = _
    rw [hAppend, show 4 * q + 24 + 1 = 4 * q + 25 by omega]
    omega
  change (signVariationSchedule q).depth + (1 + (wordSubtractSchedule q).depth) = _
  rw [hVariation, PolynomialSystems.Berkowitz.wordSubtractSchedule_depth]
  omega

private theorem sturmGuardedEndpointWord_depth (S : LayerSchedule) (q : ℕ)
    (E : SturmEndpointRegisters)
    (leftGuard rightGuard : ℕ) :
    (sturmGuardedEndpointWord S q E leftGuard rightGuard).depth =
      S.depth + q * (4 * q + 25) + 7 * q + 21 := by
  have hPrefix : (sturmPrefixProducts q).depth = 5 * q + 5 := by
    change 0 + (q + 1) * (4 + 1) = _
    omega
  change S.depth + (1 + (0 + (1 + (sturmPrefixProducts q).depth) +
    (1 + (sturmVariationDifference q).depth))) + (1 + 0) = _
  rw [hPrefix, sturmVariationDepth]
  omega

/-- The branch adds `q * (2 * q + 9) + q * (4 * q + 25) + 13 * q + 42` layers to the source. -/
theorem SturmProjectionBranch.schedule_depth (B : SturmProjectionBranch) (S : LayerSchedule) :
    (B.schedule S).depth =
      S.depth + B.q * (2 * B.q + 9) + B.q * (4 * B.q + 25) + 13 * B.q + 42 := by
  have hEndpoint : (B.endpointFrame S).depth = S.depth + B.q * (2 * B.q + 9) + 6 * B.q + 21 := by
    change S.depth + (1 + (0 + (1 + (0 + (1 + (0 + (1 + B.q) + 2)))))) +
      (1 + (0 + (1 + (rankMatchingSchedule B.q).depth))) +
      (1 + (0 + (1 + 0) + (1 + (B.q + B.q + B.q)) + (1 + 0))) +
      (1 + (0 + (1 + 0) + (1 + B.q) + (1 + 0))) = _
    rw [rankMatchingSchedule_depth]
    omega
  unfold schedule
  rw [sturmGuardedEndpointWord_depth, hEndpoint]
  omega

/-- A guarded Tarski query adds `e * (2 * e + 9) + e * (4 * e + 25) + 24 * e + 60` layers. -/
theorem sturmGuardedCompactTarskiQuery_depth (S : LayerSchedule) (e q base start : ℕ)
    (columns : ℕ → ℕ → SturmEndpointColumns) :
    (sturmGuardedCompactTarskiQuery S e q base start columns).depth =
      S.depth + e * (2 * e + 9) + e * (4 * e + 25) + 24 * e + 60 := by
  unfold sturmGuardedCompactTarskiQuery
  rw [sturmPreprocessSelect_depth, sturmCompactQueryWordFrame_depth,
    sturmCompactQueryWordBank_depth,
    sturmQueryWordBank_depth, sturmDegreeDispatch_depth]
  unfold sturmDegreeArmWorker
  rw [SturmProjectionBranch.schedule_depth]
  change S.depth + (0 + 1 + (0 + (0 + e * (2 * e + 9) + e * (4 * e + 25) + 13 * e + 42) +
    (e + e) + 3) + 1) + 1 + e + (e * 8 + 3) + 9 = _
  omega

/-- The chart query frame adds the depth of its guarded query calculation, bank routing and padding
mask. -/
theorem augmentedSturmChartWordFrame_depth (S : LayerSchedule) (m n d q t rowStart chart : ℕ) :
    let e := samplingTarskiAddressExponent n d
    (augmentedSturmChartWordFrame S m n d q t rowStart chart).depth =
      S.depth + e * (2 * e + 9) + e * (4 * e + 25) + 24 * e + 64 := by
  let W := augmentedSturmChartWordBank (bitSource S.width) m n d q t rowStart chart
  change S.depth + (1 + W.depth) = _
  unfold W
  rw [augmentedSturmChartWordBank_depth]
  unfold augmentedSturmChartRawWordBank
  rw [sturmGuardedCompactTarskiWordBank_depth]
  unfold sturmGuardedCompactTarskiWorker
  rw [sturmGuardedCompactTarskiQuery_depth]
  change S.depth + (1 + (0 + (0 + _ + _ + _ + 60) + 2 + 1)) = _
  omega

/-- The degree-address exponent controls depth. The number of parallel query words only affects
width. -/
theorem augmentedSturmChartWordFrameDepth_unary {S : List Bool → LayerSchedule}
    (hS : UnaryFn fun x => (S x).depth)
    {m n d q t rowStart chart : List Bool → ℕ} (hn : UnaryFn n) (hd : DirectoryNat d) :
    UnaryFn (fun x => (augmentedSturmChartWordFrame (S x) (m x) (n x) (d x) (q x) (t x) (rowStart x)
      (chart x)).depth) := by
  let e := DirectoryNat.samplingTarskiAddressExponent_unary hn hd
  let c := UnaryFn.const
  exact ((((hS.add (e.mul (((c 2).mul e).add (c 9)))).add (e.mul (((c 4).mul e).add (c 25)))).add
    ((c 24).mul e)).add (c 64)).of_eq (fun x => (augmentedSturmChartWordFrame_depth (S x) (m x)
      (n x) (d x) (q x) (t x) (rowStart x) (chart x)).symm)

end RelativizedClasses
