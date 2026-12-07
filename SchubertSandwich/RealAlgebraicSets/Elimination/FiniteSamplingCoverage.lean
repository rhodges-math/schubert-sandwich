import SchubertSandwich.PolynomialSystems.Elimination.SamplingShape
import SchubertSandwich.RealAlgebraicSets.Elimination.SignComponentCharts

/-! # The finite projected family reaches all connected sign components -/

namespace PolynomialSystems

open MvPolynomial Set
open scoped Classical

variable {m n d : ℕ}

/-- For every point of a sign condition, a sample of one of the bounded
charts belongs to its connected component. -/
theorem exists_bounded_chart_in_signComponent (g : Fin m → MvPolynomial (Fin n) ℝ)
    (signs : Fin m → SignType) (hd : 1 < d) (he : Even d)
    (hg : ∀ i, (g i).totalDegree ≤ d - 1) (x : Fin n → ℝ)
    (hx : ∀ i, SignType.sign (aeval x (g i)) = signs i) :
    ∃ (s : SamplingShape m n d) (t : ℝ), (sampleParameterPolynomial g s).IsRoot t ∧
      ((sampleChartCoordinates g s none).eval t ≠ 0) ∧
      (fun i => (sampleChartCoordinates g s (some i)).eval t / (sampleChartCoordinates g s
        none).eval t) ∈
        connectedComponentIn {y : Fin n → ℝ | ∀ j, SignType.sign (aeval y (g j)) = signs j} x := by
  let a : Option (LiftedSignTest (Fin m)) → ℝ := fun i => samplingRowValue i
  have ha (j) : 0 < a j := by
    change 0 < (samplingRowValue j : ℝ)
    exact_mod_cast samplingRowValue_pos j
  have h₀ : 1 ≤ a none := by simp only [a, samplingRowValue, Nat.cast_one, le_refl]
  have hInject : Function.Injective a := fun i j h => samplingRowValue_injective
    (Nat.cast_injective h)
  obtain ⟨D, k, j, ell, b, p, t, hb, hp, hRoot, hDen, hPoint⟩ :=
    exists_projected_chart_in_signComponent g signs hd he hg a ha h₀ hInject x hx
  let G := finiteLiftedSignTest g
  let f : MvPolynomial (Fin (n + 1)) ℝ := diagonalMomentConstraint d (a none)
  let P := deformedStationarityLine f G (a ∘ some) d D.val
  let q : MvPolynomial (Fin (n + 1)) ℝ := negativePurePowers (2 * d * (1 + (n + 1)))
  let R := projectedGradientCoefficient P q (sampleEquationDegree n d) k j ell
  have hCoeff (e : Fin (n + 1) →₀ ℕ) : (P.coeff e).natDegree ≤ 2 * (n + 2) :=
    (stationarityPoly_affineParamDegree f G (fun i => diagonalMomentConstraint d (a (some i)))
      D.val e).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right D.property.2 1))
  have hR : R ≠ 0 := by
    intro h
    apply hDen
    change (projectedChart R b p none).eval t = 0
    rw [h, projectedChart, projectToUnivariate, map_zero, map_zero, mul_zero, Polynomial.eval_zero]
  obtain ⟨hk, hj, hell⟩ := projectedGradientCoefficient_address_le P q (sampleEquationDegree n d)
    k j ell hCoeff hR
  obtain ⟨rows, hRows⟩ := exists_addressedActiveSet D.val D.property.2
  let s : SamplingShape m n d := ⟨rows, ⟨k, Nat.lt_succ_of_le hk⟩,
    ⟨j, Nat.lt_succ_of_le hj⟩, ⟨ell, Nat.lt_succ_of_le hell⟩, ⟨b, Nat.lt_succ_of_le hb⟩, ⟨p, hp⟩⟩
  have hEq : sampleResultantCoefficient g s = R := by
    unfold sampleResultantCoefficient
    change projectedGradientCoefficient (deformedStationarityLine f G (a ∘ some) d
      (addressedActiveSet rows))
      q (sampleEquationDegree n d) k j ell = R
    rw [hRows]
  refine ⟨s, t, ?_, ?_, ?_⟩
  · rw [sampleParameterPolynomial, hEq]
    exact hRoot
  · rw [sampleChartCoordinates, hEq]
    exact hDen
  · simpa only [sampleChartCoordinates, hEq] using hPoint

end PolynomialSystems
