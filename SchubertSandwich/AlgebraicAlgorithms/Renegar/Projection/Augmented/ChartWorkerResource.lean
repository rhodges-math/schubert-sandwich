import SchubertSandwich.AlgebraicAlgorithms.Renegar.Projection.Augmented.OriginalChartWorker
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Projection.Augmented.GramResource

/-! # Uniform clock and register bounds for all three original projection tags -/

namespace RelativizedClasses

open PolynomialSystems

private abbrev W (q : ℕ) : ℕ := 2 ^ q * 2 ^ q

/-- The raw coefficient tags use one route. The Gram tag adds two packed
input rows, one pencil circuit, and one coefficient route. -/
theorem originalChartWorker_depth_le (S : LayerSchedule) (q b m base count width : ℕ)
    (f : SamplingProjectionFields) :
    (originalChartWorker S q b m base count width f).depth ≤ S.depth + 340 * (q + 1) ^ 3 := by
  let p := chartMomentParameterOffset q m
  let g := originalChartTestOffset q f.target
  have hPos : 0 < (q + 1) ^ 3 := Nat.pow_pos (Nat.succ_pos _)
  unfold originalChartWorker
  split
  · change S.depth + (1 + 0) ≤ _
    omega
  split
  · change S.depth + (1 + 0) ≤ _
    omega
  let A := chartSturmInputRows S q base b count p g
  have h := originalGramProjection_depth_le A q b base count f.orderA f.orderB f.coefficient width
  change (originalGramProjection A q b base count f.orderA f.orderB f.coefficient width).depth ≤ _
  rw [chartSturmInputRows_depth] at h
  omega

end RelativizedClasses
