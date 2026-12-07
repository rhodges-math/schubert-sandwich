import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.EndpointAddress.Directory
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.AugmentedTruth.Profile
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.OrdinalDirectory

/-! # The start of each sparse-query test block in an augmented prior row -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- Original component tests precede the chart-major sparse-query site blocks. -/
def samplingAugmentedSturmStart (m n d chart query : ℕ) : ℕ :=
  let count := sparseSturmQueryCount (sparseProjectionTestCount m n d) (sampleFactorBound n d)
  let sites := (sturmProjectionSiteOrdinal (2 ^ samplingTarskiAddressExponent n d)).size
  (samplingProjectionOrdinal m n d).size + (chart * count + query) * sites

/-- The numerical block start and site offset give exactly the appended sign index. -/
theorem samplingAugmentedSturmIndex_address {m n d : ℕ} (s : SamplingShape m n d)
    (query : Fin (sparseSturmQueryCount (sparseProjectionTestCount m n d) (sampleFactorBound n d)))
    (site : SturmProjectionSite (2 ^ samplingTarskiAddressExponent n d)) :
    (samplingAugmentedSturmIndex s query site).val =
      samplingAugmentedSturmStart m n d ((samplingShapeOrdinal m n d).index s).val query.val +
        ((sturmProjectionSiteOrdinal (2 ^ samplingTarskiAddressExponent n d)).index site).val := by
  let A := samplingShapeOrdinal m n d
  let B := FiniteOrdinal.fin (sparseSturmQueryCount (sparseProjectionTestCount m n d)
    (sampleFactorBound n d))
  let C := sturmProjectionSiteOrdinal (2 ^ samplingTarskiAddressExponent n d)
  change (samplingProjectionOrdinal m n d).size + ((A.prod (B.prod C)).index (s, query,
    site)).val = _
  rw [FiniteOrdinal.prod_index_val A (B.prod C), FiniteOrdinal.prod_index_val B C]
  change (samplingProjectionOrdinal m n d).size + ((A.index s).val * (B.size * C.size) +
      (query.val * C.size + (C.index site).val)) =
    (samplingProjectionOrdinal m n d).size + ((A.index s).val * B.size + query.val) * C.size +
      (C.index site).val
  simp only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

end RelativizedClasses
