import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Ideal.Operations

/-! # Homogeneous representations in ideals with homogeneous generators -/

namespace PolynomialSystems

open MvPolynomial

variable {K σ : Type*} [CommRing K]

/-- Multiplication by a homogeneous polynomial shifts the degree of each homogeneous part. -/
theorem homogeneousComponent_mul_right {m d : ℕ} {q : MvPolynomial σ K}
    (hq : q.IsHomogeneous d) (hd : d ≤ m) (p : MvPolynomial σ K) :
    homogeneousComponent m (p * q) = homogeneousComponent (m - d) p * q := by
  classical
  have hsplit : homogeneousComponent m (p * q) =
      ∑ j ∈ Finset.range (p.totalDegree + 1),
        homogeneousComponent m (homogeneousComponent j p * q) := by
    rw [← map_sum, ← Finset.sum_mul, sum_homogeneousComponent]
  have hbin (j : ℕ) : homogeneousComponent m (homogeneousComponent j p * q) =
      if j = m - d then homogeneousComponent j p * q else 0 := by
    rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous j p).mul hq)]
    by_cases he : j = m - d
    · have he' : m = j + d := by omega
      rw [ite_eq_left he', ite_eq_left he]
    · have he' : m ≠ j + d := by omega
      rw [ite_eq_right he', ite_eq_right he]
  rw [hsplit]
  simp_rw [hbin]
  rw [Finset.sum_eq_single (m - d)]
  · simp
  · intro j _ hne
    simp [hne]
  · intro hmem
    have hlt : p.totalDegree < m - d := by
      rw [Finset.mem_range] at hmem
      omega
    simp [homogeneousComponent_eq_zero (m - d) (φ := p) hlt]

/-- An exactly homogeneous polynomial in a homogeneous ideal can be expressed using
homogeneous coefficients of the complementary degrees. -/
theorem exists_homogeneous_ideal_combination {ι : Type*} [Fintype ι]
    (f : ι → MvPolynomial σ K) (d : ι → ℕ) (hf : ∀ i, (f i).IsHomogeneous (d i))
    {m : ℕ} (hd : ∀ i, d i ≤ m) {p : MvPolynomial σ K} (hp : p.IsHomogeneous m)
    (hI : p ∈ Ideal.span (Set.range f)) :
    ∃ c : ι → MvPolynomial σ K, (∀ i, (c i).IsHomogeneous (m - d i)) ∧
      (∑ i, c i * f i) = p := by
  obtain ⟨r, hr⟩ := Ideal.mem_span_range_iff_exists_fun.mp hI
  refine ⟨fun i => homogeneousComponent (m - d i) (r i),
    fun i => homogeneousComponent_isHomogeneous _ _, ?_⟩
  have hc := congrArg (homogeneousComponent m) hr
  simpa only [map_sum, homogeneousComponent_mul_right (hf _) (hd _),
    homogeneousComponent_eq_self hp] using hc

end PolynomialSystems
