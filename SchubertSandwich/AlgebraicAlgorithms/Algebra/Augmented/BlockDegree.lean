import SchubertSandwich.AlgebraicAlgorithms.Algebra.Augmented.BlockState
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.AugmentedColumnBounds
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.SparseProducts.Weights
import SchubertSandwich.RealAlgebraicSets.Elimination.BlockDegreeOutput

/-! # Degrees of the connected-component and sparse moment projection families -/

namespace PolynomialSystems

open MvPolynomial Polynomial

variable {K : Type*} [CommRing K] {m n d : ℕ}

private theorem samplingRootTest_baseDegree_le (D : DegreeMeasure K)
    (g : Fin m → MvPolynomial (Fin n) K) (s : SamplingShape m n d)
    (B : ℕ) (hG : ∀ i, D.mvCoeffDegree (g i) ≤ B) (j : SamplingRootTest m n d) :
    D.polyCoeffDegree (samplingRootTestPolynomial g s j) ≤ samplingTestBaseDegree n d B := by
  rcases j with j | j
  · have h (j : ℕ) : D.polyCoeffDegree (derivative^[j] (sampleParameterPolynomial g s)) ≤
        D.polyCoeffDegree (sampleParameterPolynomial g s) := by
      induction j with
      | zero => exact le_rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        exact (D.polyCoeffDegree_derivative_le _).trans ih
    exact (h j.val).trans ((sampleParameterPolynomial_baseDegree_le D g s B hG).trans
      ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_add_left _ _)))
  · exact samplingTestPolynomial_baseDegree_le D g s B hG j

/-- Every signed Sturm query begins with a product of at most twice the sparse support. -/
abbrev samplingSturmInputDegree (n d B : ℕ) : ℕ :=
  sparseSturmSupport (sampleFactorBound n d) * (2 * samplingTestBaseDegree n d B)

/-- The coefficients of a sparse chart query meet the Sturm input degree bound in the base
variables. -/
theorem samplingRootSparse_baseDegree_le (D : DegreeMeasure K)
    (g : Fin m → MvPolynomial (Fin n) K) (s : SamplingShape m n d)
    (B : ℕ) (hG : ∀ i, D.mvCoeffDegree (g i) ≤ B)
    (query : Fin (sparseSturmQueryCount (sparseProjectionTestCount m n d) (sampleFactorBound
      n d))) :
    D.polyCoeffDegree (samplingRootSparsePolynomial g s query) ≤ samplingSturmInputDegree n d B :=
  sparseSturmPolynomial_baseDegree_le D _ _ _ (fun _ => samplingRootTest_baseDegree_le D g s B hG _)

/-- Take the larger of the original projection degree bound and the scaled Sturm projection degree
bound. -/
abbrev samplingAugmentedBaseDegree (n d B : ℕ) : ℕ :=
  max (samplingProjectionBaseDegree n d B)
    (sturmColumnGrowth (2 ^ samplingTarskiAddressExponent n d) ^ 4 * samplingSturmInputDegree n d B)

/-- Both the original projection and its appended columns fit the static next degree. -/
theorem BlockState.eliminateLastAugmented_degree_le {blocks : List RealBlock} {block : RealBlock}
    (S : BlockState (blocks ++ [block])) (d : ℕ) (hd : 1 < d) (he : Even d)
    (hG : ∀ i, (S.polynomial i).totalDegree ≤ d - 1) (B : ℕ)
    (hB : ∀ i, (S.polynomial i).totalDegree ≤ B)
    (i : Fin (S.eliminateLastAugmented d hd he hG).tests) :
    ((S.eliminateLastAugmented d hd he hG).polynomial i).totalDegree ≤
      samplingAugmentedBaseDegree block.2 d B := by
  let e := prefixBlockEquiv blocks block
  let G := fun j => splitBlockPolynomial e (S.polynomial j)
  let D := mvTotalDegreeMeasure (Fin (quantifiedVariableCount blocks + 1)) ℤ
  have hD (j : Fin S.tests) : D.mvCoeffDegree (G j) ≤ B :=
    (splitBlockPolynomial_baseDegree_le e (S.polynomial j)).trans (hB j)
  let first := S.eliminateLast d hd he hG
  let extra := projectedSturmFamily e S.polynomial d
  change ((first.appendTests extra).polynomial i).totalDegree ≤ _
  refine Fin.addCases ?_ ?_ i
  · intro j
    rw [BlockState.appendTests_original]
    exact (S.eliminateLast_degree_le d hd he hG B hB j).trans (le_max_left _ _)
  · intro j
    rw [BlockState.appendTests_extra]
    let a := (sparseProjectionOrdinal S.tests block.2 d).index.symm j
    change D.degree (sturmProjectionColumn (sampleParameterPolynomial G a.1)
      (samplingRootSparsePolynomial G a.1 a.2.1) a.2.2) ≤ _
    have hp : D.polyCoeffDegree (sampleParameterPolynomial G a.1) ≤ samplingSturmInputDegree
      block.2 d B := by
      apply (sampleParameterPolynomial_baseDegree_le D G a.1 B hD).trans
      have hT : sampleBaseDegreeBound block.2 d B ≤ samplingTestBaseDegree block.2 d B :=
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_add_left _ _)
      have hs : 0 < sparseSturmSupport (sampleFactorBound block.2 d) := by
        unfold sparseSturmSupport
        exact Nat.mul_pos (by decide) ((by decide : 0 < 1).trans_le (le_max_left _ _))
      exact hT.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (Nat.le_mul_of_pos_left
        _ hs))
    exact (sturmProjectionColumn_degree_le D _ _ hp
      (samplingRootSparse_baseDegree_le D G a.1 B hD a.2.1) a.2.2).trans (le_max_right _ _)

end PolynomialSystems
