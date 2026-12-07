import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.AugmentedChart.Run
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.ChartColumn.Core
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Readout.OrdinalProductRead

/-! # Decode the chart, sparse query and local site for a projection column -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev Query (m n d : ℕ) :=
  sparseSturmQueryCount (sparseProjectionTestCount m n d) (sampleFactorBound n d)

private abbrev Cap (n d : ℕ) := 2 ^ samplingTarskiAddressExponent n d

private abbrev Site (n d : ℕ) := (sturmProjectionSiteOrdinal (Cap n d)).size

/-- The sparse projection ordinal uses chart-major order, then query and site. -/
def sparseProjectionFields (m n d ordinal : ℕ) : ℕ × ℕ × ℕ :=
  ⟨ordinal / (Query m n d * Site n d), ordinal / Site n d % Query m n d, ordinal % Site n d⟩

/-- Decoding the ordinal of a sparse projection test returns its chart, query and site indices. -/
theorem sparseProjectionFields_at {m n d : ℕ} (s : SamplingShape m n d)
    (query : Fin (Query m n d)) (site : SturmProjectionSite (Cap n d)) :
    sparseProjectionFields m n d ((sparseProjectionOrdinal m n d).index (s, query, site)).val =
      ⟨((samplingShapeOrdinal m n d).index s).val, query.val, ((sturmProjectionSiteOrdinal
        (Cap n d)).index site).val⟩ := by
  let A := samplingShapeOrdinal m n d
  let B := FiniteOrdinal.fin (Query m n d)
  let C := sturmProjectionSiteOrdinal (Cap n d)
  let i := ((A.prod (B.prod C)).index (s, query, site)).val
  let j := ((B.prod C).index (query, site)).val
  have ha : i / (B.size * C.size) = (A.index s).val :=
    FiniteOrdinal.prod_index_div_apply A (B.prod C) s (query, site)
  have hb : i % (B.size * C.size) = j :=
    FiniteOrdinal.prod_index_mod_apply A (B.prod C) s (query, site)
  have hbq : j / C.size = query.val := FiniteOrdinal.prod_index_div_apply B C query site
  have hbs : j % C.size = (C.index site).val := FiniteOrdinal.prod_index_mod_apply B C query site
  change (i / (B.size * C.size), i / C.size % B.size, i % C.size) = _
  rw [ha, ← Nat.mod_mul_left_div_self i C.size B.size, ← Nat.mod_mul_left_mod i B.size C.size,
    hb, hbq, hbs]

private theorem sparseProjectionSiteCount_directory {n d : List Bool → ℕ}
    (hn : UnaryFn n) (hd : DirectoryNat d) : DirectoryNat (fun x => Site (n x) (d x)) := by
  let c := DirectoryNat.twoPow (DirectoryNat.samplingTarskiAddressExponent_unary hn hd)
  let L := (c.powUnary (.const 8)).mul (.constant 2)
  let R := (c.powUnary (.const 2)).mul ((DirectoryNat.constant 13).mul ((c.powUnary (.const 3)).mul
    (.constant 2)))
  exact (L.mul R).congr fun x => (sturmProjectionSiteOrdinal_size (Cap (n x) (d x))).symm

private theorem sparseProjectionQueryCount_directory {m n d : List Bool → ℕ}
    (hm : DirectoryNat m) (hn : UnaryFn n) (hd : DirectoryNat d) :
    DirectoryNat (fun x => Query (m x) (n x) (d x)) := by
  let D := DirectoryNat.sampleFactorBound_field hn hd
  let K := DirectoryNat.sparseSturmSupport_unary D
  let C := (D.add (.constant 1)).add (hm.add (.constant 2))
  exact (((DirectoryNat.constant 2).mul C).add (.constant 1)).powUnary K

/-- Every sparse projection circuit uses the same retained chart and arithmetic budget. -/
noncomputable def sparseProjectionWorker (S : LayerSchedule)
    (q n b m d base scale size weight ordinal : ℕ) : LayerSchedule :=
  let f := sparseProjectionFields m n d ordinal
  let T := augmentedChartRun S q n b m d base scale size weight f.1
  let cap := Cap n d
  let width := integerGridDeterminantWidth (base ^ b)
    (sturmColumnSampleBits b cap (samplingSturmInputWeight scale size weight) base)
  augmentedSturmChartColumn T q m n b d base cap width f.2.1 f.2.2

/-- Every sparse projection circuit consumes exactly the source literals. -/
theorem sparseProjectionWorker_literalCount (S : LayerSchedule)
    (q n b m d base scale size weight ordinal : ℕ) :
    (sparseProjectionWorker S q n b m d base scale size weight ordinal).literalCount
      = S.literalCount := by
  dsimp only [sparseProjectionWorker, augmentedSturmChartColumn, sturmSiteOrdinalSchedule,
    sturmSiteDispatchSchedule, LayerSchedule.withInputCount]
  rw [sturmPreparedRowsStage_literalCount]
  let chart := (sparseProjectionFields m n d ordinal).1
  change (augmentedChartRun S q n b m d base scale size weight chart).literalCount = S.literalCount
  exact augmentedChartRun_literalCount S q n b m d base scale size weight chart

/-- Each sparse projection circuit has a polynomial-time directory given its ordinal and a
sufficiently large unary moment width. -/
theorem sparseProjectionWorker_directory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {q n b m d base scale size weight ordinal momentBits : List Bool → ℕ}
    (hq : UnaryFn q) (hn : UnaryFn n) (hb : UnaryFn b) (hm : DirectoryNat m) (hd : DirectoryNat d)
    (hBase : DirectoryNat base) (ht : UnaryFn scale) (hL : UnaryFn size) (hW : DirectoryNat weight)
    (hi : DirectoryNat ordinal) (ha : UnaryFn momentBits) (hMoment : ∀ x, 6 * m x + 3 ≤ 2 ^
      momentBits x) :
    LayerDirectory (fun x => sparseProjectionWorker (S x) (q x) (n x) (b x) (m x) (d x) (base x)
      (scale x) (size x) (weight x) (ordinal x)) := by
  let Q := sparseProjectionQueryCount_directory hm hn hd
  let J := sparseProjectionSiteCount_directory hn hd
  let chart := hi.div (Q.mul J)
  let query := (hi.div J).mod Q
  let site := hi.mod J
  let U := augmentedChartRun_directory hS hq hn hb hm hd hBase ht hL hW chart ha hMoment
  let cap := DirectoryNat.twoPow (DirectoryNat.samplingTarskiAddressExponent_unary hn hd)
  have width := (DirectoryNat.samplingSturmColumnArithmeticFields hb hn hd ht hL hW hBase).2.2
  exact augmentedSturmChartColumn_directory U hq hm hn hb hd hBase cap width query site

end RelativizedClasses
