import SchubertSandwich.PolynomialSystems.Elimination.RawGradientResultant
import SchubertSandwich.PolynomialSystems.Elimination.ComponentSampleFamily

/-! # Finite chart factors extracted from the coefficients of the raw resultant -/

namespace PolynomialSystems

open MvPolynomial
open scoped Classical

variable {n d : ℕ}

/-- The projective row left after removing the one extra affine coordinate. -/
def projectLiftedRow (v : Option (Fin (n + 1)) → ℂ) : Option (Fin n) → ℂ :=
  fun j => v ((dropLiftCoordinateEquiv n).symm (some j))

/-- One readout in the extra coordinate preserves every finite row of a
normalized nested resultant, and all three readouts take place over the reals. -/
theorem exists_projectedGradient_factors
    (P : MvPolynomial (Fin (n + 1)) (Polynomial ℝ)) (q : MvPolynomial (Fin (n + 1)) ℝ)
    (samples : NestedResultantSamples (nestedGradientLine P q) d) :
    ∃ (ell : ℕ) (I : Finset (Fin (d ^ (n + 1)))) (c : ℂ), c ≠ 0 ∧
      (∀ i ∈ I, projectLiftedRow (samples.rows i) ≠ 0) ∧
      map Complex.ofRealHom (projectedGradientCoefficient P q d samples.orderFirst
        samples.orderSecond ell) =
        C c * ∏ i ∈ I, projectiveLinear (projectLiftedRow (samples.rows i)) ∧
      ∀ i, samples.rows i none ≠ 0 → i ∈ I ∧
        projectLiftedRow (samples.rows i) none = samples.rows i none ∧
        ∀ j : Fin n, projectLiftedRow (samples.rows i) (some j) = samples.rows i (some j.succ) := by
  let M := Polynomial.mapRingHom (Polynomial.mapRingHom Complex.ofRealHom)
  let R := symbolicResultant (gradientPencil P q) d
  let R' := symbolicResultant (nestedGradientLine P q) d
  have hR : map M R = R' := by
    rw [show R = symbolicResultant (gradientPencil P q) d from rfl, map_symbolicResultant]
    congr 1
    funext i
    exact (nestedGradientLine_eq_map P q i).symm
  have hCoeff : nestedCoefficient R' samples.orderFirst samples.orderSecond =
      specializePolynomial 0 samples.second := nestedCoefficient_eq_specialize samples.first_eq
        samples.second_eq
  let v := samples.rows
  have hv (i : Fin (d ^ (n + 1))) : v i ≠ 0 := by
    intro he
    have h := samples.norm_rows i
    change ‖v i‖ = 1 at h
    rw [he, norm_zero] at h
    exact zero_ne_one h
  let T := optionEquivLeft ℂ (Option (Fin n))
    (rename (dropLiftCoordinateEquiv n) (C samples.scalar * ∏ i, projectiveLinear (v i)))
  let ell := T.natTrailingDegree
  let I := Finset.univ.filter (fun i => projectLiftedRow (v i) ≠ 0)
  obtain ⟨c, hc, _, hCoe, hIn⟩ := first_coefficient_dropLiftCoordinate v hv samples.scalar_ne
  refine ⟨ell, I, c, hc, fun i hi => (Finset.mem_filter.mp hi).2, ?_, fun i hi => ?_⟩
  · change map Complex.ofRealHom (dropLiftCoefficient (nestedCoefficient R _ _) ell) = _
    rw [map_dropLiftCoefficient, map_nestedCoefficient, show
      map (Polynomial.mapRingHom (Polynomial.mapRingHom Complex.ofRealHom)) R = R' from hR,
      hCoeff, samples.factor_eq]
    exact hCoe
  · obtain ⟨hV, h₀, hJ⟩ := hIn i hi
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV⟩, h₀, hJ⟩

end PolynomialSystems
