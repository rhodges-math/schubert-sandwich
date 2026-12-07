import SchubertSandwich.PolynomialSystems.Elimination.ContinuousSamplingCharts
import SchubertSandwich.PolynomialSystems.Elimination.DistinctRootDegree

/-! # Sampling charts with nonzero leading coefficients -/

namespace PolynomialSystems

open Polynomial

private theorem gcdDegree_normalize_left (p q : Polynomial ℝ) (hp : p ≠ 0) :
    (EuclideanDomain.gcd (normalize p) q).natDegree = (EuclideanDomain.gcd p q).natDegree := by
  let d := EuclideanDomain.gcd p q
  let e := EuclideanDomain.gcd (normalize p) q
  have hd : d ≠ 0 := fun h => hp (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_left _ _))
  have he : e ≠ 0 := fun h => (monic_normalize hp).ne_zero
    (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_left _ _))
  have hED : e ∣ d := EuclideanDomain.dvd_gcd (dvd_normalize_iff.mp (EuclideanDomain.gcd_dvd_left
    _ _))
    (EuclideanDomain.gcd_dvd_right _ _)
  have hDE : d ∣ e := EuclideanDomain.dvd_gcd (dvd_normalize_iff.mpr (EuclideanDomain.gcd_dvd_left
    _ _))
    (EuclideanDomain.gcd_dvd_right _ _)
  exact le_antisymm (natDegree_le_of_dvd hED hd) (natDegree_le_of_dvd hDE he)

private theorem gcdDegree_map_real_complex (p q : Polynomial ℝ) :
    (EuclideanDomain.gcd (p.map Complex.ofRealHom) (q.map Complex.ofRealHom)).natDegree =
      (EuclideanDomain.gcd p q).natDegree := by
  rw [Polynomial.gcd_map, natDegree_map_eq_of_injective Complex.ofReal_injective]

private theorem isRoot_normalize_iff' (p : Polynomial ℝ) (hp : p ≠ 0) (x : ℝ) :
    (normalize p).IsRoot x ↔ p.IsRoot x := by
  rw [← mem_roots (monic_normalize hp).ne_zero, roots_normalize, mem_roots hp]

variable {T ι : Type*} [TopologicalSpace T] [FirstCountableTopology T] [PreconnectedSpace T] {n : ℕ}

/-- A chart with stable degree and fixed gcd degrees can be normalized and
continued using only the original real coefficient families. -/
theorem exists_sampling_chart_of_gcdDegrees (p : T → Polynomial ℝ)
    (U : Option (Fin n) → T → Polynomial ℝ) (Q : ι → T → Polynomial ℝ) {d b c : ℕ}
    (hp : ∀ s, p s ≠ 0) (hd : ∀ s, (p s).natDegree = d)
    (hU : ∀ j s, (U j s).natDegree ≤ b) (hQ : ∀ i s, (Q i s).natDegree ≤ c)
    (hpC : ∀ j ≤ d, Continuous (fun s => (p s).coeff j))
    (hUC : ∀ i j, Continuous (fun s => (U i s).coeff j))
    (hQC : ∀ i j, Continuous (fun s => (Q i s).coeff j))
    (hGcdDeriv : ∀ s t, (EuclideanDomain.gcd (p s) (p s).derivative).natDegree =
      (EuclideanDomain.gcd (p t) (p t).derivative).natDegree)
    (hGcdU : ∀ s t, (EuclideanDomain.gcd (p s) (U none s)).natDegree =
      (EuclideanDomain.gcd (p t) (U none t)).natDegree)
    (hGcdQ : ∀ i s t, (EuclideanDomain.gcd (p s) (Q i s)).natDegree =
      (EuclideanDomain.gcd (p t) (Q i t)).natDegree)
    (t : T) (r : ℝ) (hr : (p t).IsRoot r) (hDen : (U none t).eval r ≠ 0) :
    ∃ ρ : T → ℝ, Continuous ρ ∧ ρ t = r ∧ (∀ s, (p s).IsRoot (ρ s)) ∧
      (∀ s, (U none s).eval (ρ s) ≠ 0) ∧
      Continuous (fun s => realChartPoint (fun j => U j s) (ρ s)) ∧
      ∀ i s, SignType.sign ((Q i s).eval (ρ s)) = SignType.sign ((Q i t).eval r) := by
  let P := fun s => normalize (p s)
  have hDeg (s : T) : (P s).natDegree = d := (natDegree_normalize).trans (hd s)
  have hCoe (j : ℕ) (hj : j ≤ d) : Continuous (fun s => (P s).coeff j) := by
    have he (s : T) : (P s).coeff j = (p s).coeff j * ((p s).coeff d)⁻¹ := by
      rw [show P s = normalize (p s) from rfl, normalize_apply, coe_normUnit_of_ne_zero (hp s),
        coeff_mul_C, ← coeff_natDegree, hd s]
    simp_rw [he]
    exact (hpC j hj).mul ((hpC d le_rfl).inv₀ (fun s => by
      rw [← hd s, coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (hp s)))
  have hCard (s t : T) : ((P s).map Complex.ofRealHom).roots.toFinset.card =
      ((P t).map Complex.ofRealHom).roots.toFinset.card := by
    simp only [P, map_normalize, roots_normalize, card_complex_roots_eq_degree_sub_gcd (hp _),
      hd, hGcdDeriv s t]
  have hDegreeCast (V : T → Polynomial ℝ)
      (hV : ∀ s t, (EuclideanDomain.gcd (p s) (V s)).natDegree =
        (EuclideanDomain.gcd (p t) (V t)).natDegree) (s t : T) :
      (EuclideanDomain.gcd ((P s).map Complex.ofRealHom) ((V s).map Complex.ofRealHom)).natDegree =
        (EuclideanDomain.gcd ((P t).map Complex.ofRealHom) ((V t).map
          Complex.ofRealHom)).natDegree := by
    simp only [P, gcdDegree_map_real_complex, gcdDegree_normalize_left _ _ (hp _), hV s t]
  obtain ⟨ρ, hρ, hρt, hRoot, hDenom, hC, hSign⟩ := exists_continuous_sampling_chart P U Q
    (fun s => monic_normalize (hp s)) hDeg hU hQ hCoe hUC hQC hCard (hDegreeCast (U none) hGcdU)
    (fun i => hDegreeCast (Q i) (hGcdQ i)) t r ((isRoot_normalize_iff' _ (hp t) r).mpr hr) hDen
  exact ⟨ρ, hρ, hρt, fun s => (isRoot_normalize_iff' _ (hp s) (ρ s)).mp (hRoot s), hDenom, hC,
    hSign⟩

end PolynomialSystems
