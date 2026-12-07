import SchubertSandwich.PolynomialSystems.Elimination.SamplingProjectionTests

/-! # Consequences of a fixed projection-test zero pattern -/

namespace PolynomialSystems

open MvPolynomial

private theorem same_coefficient_support {p q : Polynomial ℝ} {B : ℕ}
    (hp : p.natDegree ≤ B) (hq : q.natDegree ≤ B)
    (h : ∀ j ≤ B, p.coeff j = 0 ↔ q.coeff j = 0) :
    p.natDegree = q.natDegree ∧ (p = 0 ↔ q = 0) := by
  have hSupp : p.support = q.support := by
    ext j
    by_cases hj : j ≤ B
    · exact Polynomial.mem_support_iff.trans ((not_congr (h j hj)).trans
      Polynomial.mem_support_iff.symm)
    · have hpj := Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt (lt_of_not_ge hj))
      have hqj := Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt (lt_of_not_ge hj))
      simp only [Polynomial.mem_support_iff, hpj, hqj]
  have he : p.degree = q.degree := by rw [Polynomial.degree, Polynomial.degree, hSupp]
  exact ⟨Polynomial.natDegree_eq_of_degree_eq he, by rw [← Polynomial.support_eq_empty, hSupp,
    Polynomial.support_eq_empty]⟩

variable {m n d : ℕ}

/-- Equality of the projection zero tests fixes both degrees and zero-polynomial flags. -/
theorem samplingProjection_profile_degrees (g h : Fin m → MvPolynomial (Fin n) ℝ)
    (s : SamplingShape m n d)
    (hProfile : ∀ addr, samplingProjectionTest g s addr = 0 ↔ samplingProjectionTest h s addr = 0) :
    ((sampleParameterPolynomial g s).natDegree = (sampleParameterPolynomial h s).natDegree ∧
      (sampleParameterPolynomial g s = 0 ↔ sampleParameterPolynomial h s = 0)) ∧
    ∀ a, (samplingTestPolynomial g s a).natDegree = (samplingTestPolynomial h s a).natDegree ∧
      (samplingTestPolynomial g s a = 0 ↔ samplingTestPolynomial h s a = 0) := by
  exact ⟨same_coefficient_support (sampleParameterPolynomial_degree_le g s)
      (sampleParameterPolynomial_degree_le h s) (fun j hj => hProfile (.parameterCoeff ⟨j,
        Nat.lt_succ_of_le hj⟩)),
    fun a => same_coefficient_support (samplingTestPolynomial_natDegree_le g s a)
      (samplingTestPolynomial_natDegree_le h s a) (fun j hj => hProfile (.testCoeff a ⟨j,
        Nat.lt_succ_of_le hj⟩))⟩

/-- The same tests fix the common-factor degree for each of the polynomial targets. -/
theorem samplingProjection_profile_gcd (g h : Fin m → MvPolynomial (Fin n) ℝ)
    (s : SamplingShape m n d) (hg : sampleParameterPolynomial g s ≠ 0)
    (hProfile : ∀ addr, samplingProjectionTest g s addr = 0 ↔ samplingProjectionTest h s addr = 0)
    (a : SamplingTestTarget m) :
    (EuclideanDomain.gcd (sampleParameterPolynomial g s) (samplingTestPolynomial g s a)).natDegree =
      (EuclideanDomain.gcd (sampleParameterPolynomial h s) (samplingTestPolynomial h s
        a)).natDegree := by
  let P := sampleParameterPolynomial g s
  let P' := sampleParameterPolynomial h s
  let Q := samplingTestPolynomial g s a
  let Q' := samplingTestPolynomial h s a
  obtain ⟨⟨hP, hP₀⟩, hTest⟩ := samplingProjection_profile_degrees g h s hProfile
  obtain ⟨hQ, hQ₀⟩ := hTest a
  have hp' : P' ≠ 0 := fun h => hg (hP₀.mpr h)
  apply gcdDegree_eq_of_rankTests P Q P' Q' hg hp' hP hQ hQ₀
  intro k hk
  rw [← hP, ← hQ]
  let m' : Fin (sampleFactorBound n d + 1) := ⟨P.natDegree,
    Nat.lt_succ_of_le (sampleParameterPolynomial_degree_le g s)⟩
  let n' : Fin (sampleTestDegreeBound n d + 1) := ⟨Q.natDegree,
    Nat.lt_succ_of_le (samplingTestPolynomial_natDegree_le g s a)⟩
  have hk' : k ≤ sampleFactorBound n d + sampleTestDegreeBound n d := hk.trans (Nat.add_le_add
    (sampleParameterPolynomial_degree_le g s) (samplingTestPolynomial_natDegree_le g s a))
  exact hProfile (.gramCoeff a m' n' ⟨k, Nat.lt_succ_of_le hk'⟩)

end PolynomialSystems
