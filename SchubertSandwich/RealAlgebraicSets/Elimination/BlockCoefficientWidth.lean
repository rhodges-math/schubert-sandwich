import SchubertSandwich.RealAlgebraicSets.Elimination.BlockState
import SchubertSandwich.PolynomialSystems.Elimination.ProjectionHeightSize

/-! # Coefficient growth for the block projection of a Boolean matrix -/

namespace PolynomialSystems

open MvPolynomial

/-- Total coefficient magnitude uses the given common exponent. -/
abbrev BlockState.FitsWeight {blocks : List RealBlock} (S : BlockState blocks) (W : ℕ) : Prop :=
  ∀ i, WithinExponent W ((intMagnitudeMeasure.mvCoefficients _).weight (S.polynomial i))

/-- Eliminating the last block preserves the updated coefficient-weight cap. -/
theorem BlockState.eliminateLast_fitsWeight {blocks : List RealBlock} {block : RealBlock}
    (S : BlockState (blocks ++ [block])) (d : ℕ) (hd : 1 < d) (he : Even d)
    (hDeg : ∀ i, (S.polynomial i).totalDegree ≤ d - 1)
    {s L W : ℕ} (hn : block.2 + 2 ≤ s) (hTests : WithinExponent L S.tests)
    (hD : WithinExponent L d) (hW : S.FitsWeight W) :
    (S.eliminateLast d hd he hDeg).FitsWeight
      ((W + 1) * 2 ^ (64 * samplingDimensionExponent s L)) := by
  intro i
  let e := prefixBlockEquiv blocks block
  let G := fun j => splitBlockPolynomial e (S.polynomial j)
  let a := (samplingProjectionOrdinal S.tests block.2 d).index.symm i
  let D := intMagnitudeMeasure.mvCoefficients (Fin (quantifiedVariableCount blocks + 1))
  let B := 2 ^ W
  let A := samplingResultantWeight S.tests block.2 d B
  have hGm (j : Fin S.tests) : (D.mvCoefficients (Fin block.2)).weight (G j) ≤ B :=
    (intMagnitudeMeasure.splitBlockPolynomial_weight_le e _).trans (hW j)
  have hGd (j : Fin S.tests) : (G j).totalDegree ≤ d - 1 :=
    (splitBlockPolynomial_totalDegree_le e _).trans (hDeg j)
  have hA := sampleResultantCoefficient_weight_le D G a.1 B hd (Nat.one_le_of_lt (Nat.two_pow_pos
    _)) hGd hGm
  have hBound := samplingProjectionTest_weight_le D G a.1 A B hA hGm a.2
  have hExp := samplingProjection_scaledExponent (W := W) hn hTests hD
  have hFactor := samplingProjectionHeightFactor_le hn hD
  exact (ScaledExponent.mono hExp hFactor).narrow hBound

end PolynomialSystems
