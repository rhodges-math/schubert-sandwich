import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.AugmentedTruth.Core
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.AugmentedTruth.Tables

/-! # Read the original guards and added Sturm factors from one prior-state row -/

namespace PolynomialSystems

open RelativizedClasses MvPolynomial Polynomial

variable {blocks : List RealBlock} {block : RealBlock}

/-- The suffix holds the sparse-query sign tests at the same chart address. -/
def samplingAugmentedSturmIndex {m n d : ℕ} (s : SamplingShape m n d)
    (query : Fin (sparseSturmQueryCount (sparseProjectionTestCount m n d) (sampleFactorBound n d)))
    (site : SturmProjectionSite (2 ^ samplingTarskiAddressExponent n d)) :
    Fin ((samplingProjectionOrdinal m n d).size + (sparseProjectionOrdinal m n d).size) :=
  ((sparseProjectionOrdinal m n d).index (s, query, site)).natAdd (samplingProjectionOrdinal
    m n d).size

/-- At an added Sturm address, the augmented sign vector equals the specialized projection-column
sign for that chart, query and site. -/
theorem BlockState.eliminateLastAugmented_signVector_sturm (S : BlockState (blocks ++ [block]))
    (base : Fin (quantifiedVariableCount blocks + 1) → ℝ)
    {d : ℕ} (hd : 1 < d) (he : Even d)
    (hDegree : ∀ i, (S.polynomial i).totalDegree ≤ d - 1)
    (s : SamplingShape S.tests block.2 d)
    (query : Fin (sparseSturmQueryCount (sparseProjectionTestCount S.tests block.2 d)
      (sampleFactorBound block.2 d))) (site : SturmProjectionSite (2 ^ samplingTarskiAddressExponent
        block.2 d)) :
    let G := fun j => splitBlockPolynomial (prefixBlockEquiv blocks block) (S.polynomial j)
    (S.eliminateLastAugmented d hd he hDegree).signVector base (samplingAugmentedSturmIndex
      s query site) =
      SignType.sign (samplingBaseEval base
        (sturmProjectionColumn (sampleParameterPolynomial G s) (samplingRootSparsePolynomial G s
          query) site)) := by
  intro G
  let T := S.eliminateLast d hd he hDegree
  let F := projectedSturmFamily (prefixBlockEquiv blocks block) S.polynomial d
  let o := (sparseProjectionOrdinal S.tests block.2 d).index
  let i := o (s, query, site)
  change SignType.sign (samplingBaseEval base ((T.appendTests F).polynomial (i.natAdd T.tests))) = _
  rw [BlockState.appendTests_extra T F i]
  let a := o.symm (o (s, query, site))
  change SignType.sign (samplingBaseEval base
    (sturmProjectionColumn (sampleParameterPolynomial G a.1) (samplingRootSparsePolynomial G a.1
      a.2.1) a.2.2)) = _
  have ha : a = (s, query, site) := o.symm_apply_apply _
  rw [ha]

end PolynomialSystems
