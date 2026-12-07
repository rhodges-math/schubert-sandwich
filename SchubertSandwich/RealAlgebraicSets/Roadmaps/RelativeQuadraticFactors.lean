import Mathlib.RingTheory.Polynomial.IsIntegral
import SchubertSandwich.RealAlgebraicSets.Roadmaps.QuadraticFactors
import SchubertSandwich.RealAlgebraicSets.Roadmaps.RelativeRealClosure

/-! # The degree-two factorization bound in the relative algebraic field

Monic factors of a monic polynomial over the relative algebraic field
have all coefficients in the same field by transitivity of integrality.
-/

namespace RealAlgebraicSets

open Polynomial Filter

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

private theorem exists_map_eq_of_integral_coeff {q : Polynomial L}
    (h : ∀ i, IsIntegral K (q.coeff i)) :
    ∃ q' : Polynomial (algebraicClosure K L),
      q'.map (algebraMap (algebraicClosure K L) L) = q := by
  refine ⟨∑ i ∈ q.support, monomial i ⟨q.coeff i, mem_algebraicClosure_iff'.mpr (h i)⟩, ?_⟩
  conv_rhs => rw [q.as_sum_support]
  simp only [Polynomial.map_sum, Polynomial.map_monomial]
  exact Finset.sum_congr rfl fun _ _ => rfl

/-- The factor degree bound descends to the relative algebraic closure. -/
theorem hasQuadraticFactors_algebraicClosure (hL : HasQuadraticFactors L) :
    HasQuadraticFactors (algebraicClosure K L) := by
  intro p hp
  by_contra hn
  let A := algebraicClosure K L
  let f := algebraMap A L
  let u : Polynomial A := p * C p.leadingCoeff⁻¹
  have hpc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp.ne_zero
  have huc : u.Monic := monic_mul_leadingCoeff_inv hp.ne_zero
  have hunit : IsUnit (C p.leadingCoeff⁻¹) := isUnit_C.mpr (inv_ne_zero hpc).isUnit
  have hui : Irreducible u := (associated_mul_unit_right _ _ hunit).irreducible hp
  have hdeg : (u.map f).natDegree = p.natDegree := by
    rw [natDegree_map_eq_of_injective f.injective, natDegree_mul_C_of_isUnit
      (inv_ne_zero hpc).isUnit]
  obtain ⟨q, r, hfac, hq, hqdeg, hrdeg, _⟩ :=
    exists_small_factorization hL (show 2 < (u.map f).natDegree by rw [hdeg]; omega)
  have hr : r.Monic := by
    have h := (huc.map f).leadingCoeff
    change (u.map f).leadingCoeff = 1 at h
    rw [hfac, leadingCoeff_mul, hq.leadingCoeff, one_mul] at h
    exact h
  have hqdiv : q ∣ u.map f := ⟨r, hfac⟩
  have hrdiv : r ∣ u.map f := ⟨q, hfac.trans (mul_comm _ _)⟩
  obtain ⟨q', hq'⟩ := exists_map_eq_of_integral_coeff (K := K) fun i =>
    isIntegral_trans _ (Polynomial.isIntegral_coeff_of_dvd u q huc hq hqdiv i)
  obtain ⟨r', hr'⟩ := exists_map_eq_of_integral_coeff (K := K) fun i =>
    isIntegral_trans _ (Polynomial.isIntegral_coeff_of_dvd u r huc hr hrdiv i)
  have hqMap : q'.map f = q := hq'
  have hrMap : r'.map f = r := hr'
  have heq : u = q' * r' := by
    apply Polynomial.map_injective f f.injective
    simpa only [Polynomial.map_mul, hqMap, hrMap] using hfac
  have hqpos : 0 < q'.natDegree := by
    rw [← natDegree_map_eq_of_injective f.injective q', hqMap]
    omega
  have hrpos : 0 < r'.natDegree := by
    rwa [← natDegree_map_eq_of_injective f.injective r', hrMap]
  exact (hui.isUnit_or_isUnit heq).elim (not_isUnit_of_natDegree_pos _ hqpos)
    (not_isUnit_of_natDegree_pos _ hrpos)

/-- The ordered algebraic extension by one infinitesimal preserves the factor bound. -/
theorem hasQuadraticFactors_infinitesimalField {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (hK : HasQuadraticFactors K) : HasQuadraticFactors
      (InfinitesimalField K) :=
  hasQuadraticFactors_algebraicClosure (hasQuadraticFactors_germ hK _)

end RealAlgebraicSets
