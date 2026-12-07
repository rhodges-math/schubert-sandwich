import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.AugmentedDegree
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.RefinedSignComponents
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.SparseProducts.ThomRoute
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Sparse.TernarySturm

/-! # Include sparse moment coefficient columns in each projected formula -/

namespace PolynomialSystems

open MvPolynomial Polynomial RelativizedClasses

/-- The count includes the full Thom name, denominator and input test columns. -/
abbrev sparseProjectionTestCount (m n d : ℕ) := (samplingSparseTestOrdinal m n d).size

/-- Each chart's parameter contributes one circuit for each sparse query and bounded degree site. -/
def sparseProjectionOrdinal (m n d : ℕ) :
    FiniteOrdinal (SamplingShape m n d ×
      Fin (sparseSturmQueryCount (sparseProjectionTestCount m n d) (sampleFactorBound n d)) ×
      SturmProjectionSite (2 ^ samplingTarskiAddressExponent n d)) :=
  (samplingShapeOrdinal m n d).prod
    ((FiniteOrdinal.fin _).prod (sturmProjectionSiteOrdinal _))

/-- The derivative-first query input uses the same order as the physical chart bank. -/
noncomputable def samplingRootSparsePolynomial {K : Type*} [CommRing K] {m n d : ℕ}
    (g : Fin m → MvPolynomial (Fin n) K) (s : SamplingShape m n d)
    (query : Fin (sparseSturmQueryCount (sparseProjectionTestCount m n d) (sampleFactorBound
      n d))) :
    Polynomial K :=
  sparseSturmPolynomial
    (fun i => samplingRootTestPolynomial g s ((samplingSparseTestOrdinal m n d).index.symm i))
    (sparseSturmQueryAt _ _ query)

/-- The additional projection tests are the coefficient sign tests over the earlier variables. -/
noncomputable def projectedSturmFamily {w m n b : ℕ} (e : Fin w ≃ Fin n ⊕ Fin b)
    (g : Fin m → MvPolynomial (Fin w) ℤ) (d : ℕ) :
    Fin (sparseProjectionOrdinal m n d).size → MvPolynomial (Fin b) ℤ :=
  fun i =>
    let (s, query, site) := (sparseProjectionOrdinal m n d).index.symm i
    let G := fun j => splitBlockPolynomial e (g j)
    sturmProjectionColumn (sampleParameterPolynomial G s) (samplingRootSparsePolynomial G s
      query) site

/-- The original sign tests precede the sparse Sturm coefficient tests. -/
noncomputable def augmentedProjectedFamily {w m n b : ℕ} (e : Fin w ≃ Fin n ⊕ Fin b)
    (g : Fin m → MvPolynomial (Fin w) ℤ) (d : ℕ) :
    Fin ((samplingProjectionOrdinal m n d).size + (sparseProjectionOrdinal m n d).size) →
      MvPolynomial (Fin b) ℤ :=
  Fin.addCases (projectedBlockFamily e g d) (projectedSturmFamily e g d)

/-- Project the connected-component certificate, then append the sparse Sturm tests. -/
noncomputable def BlockState.eliminateLastAugmented {blocks : List RealBlock} {block : RealBlock}
    (S : BlockState (blocks ++ [block])) (d : ℕ) (hd : 1 < d) (he : Even d)
    (hG : ∀ i, (S.polynomial i).totalDegree ≤ d - 1) : BlockState blocks :=
  (S.eliminateLast d hd he hG).appendTests (projectedSturmFamily (prefixBlockEquiv blocks block)
    S.polynomial d)

/-- Extra sign columns leave the recursively quantified truth unchanged. -/
theorem BlockState.eliminateLastAugmented_holds {blocks : List RealBlock} {block : RealBlock}
    (S : BlockState (blocks ++ [block])) (d : ℕ) (hd : 1 < d) (he : Even d)
    (hG : ∀ i, (S.polynomial i).totalDegree ≤ d - 1) (x : ℝ) :
    quantifyRealBlocks blocks (S.eliminateLastAugmented d hd he hG).truth x =
      quantifyRealBlocks (blocks ++ [block]) S.truth x :=
  S.eliminateLast_holds d hd he hG x

end PolynomialSystems
