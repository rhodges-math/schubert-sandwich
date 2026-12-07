import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Factor.Avoid
import Mathlib.Topology.Algebra.Polynomial

/-! # Factors layer: coefficient bounds of the child

A monic rational polynomial whose complex roots lie in the disc of radius `2^r` has coefficients
of absolute value at most `2^(r·n) · 2^n`, `n` its degree; the rounded factor's numerators
`⌊2^prec · c_j⌋ = 2^prec · (rounded coefficient)` are therefore below `2^(prec + r·n + n + 1)`. -/

namespace RelativizedClasses

open Complex Polynomial PolynomialSystems

/-- The recovery is monic of its assigned degree. -/
theorem factor_rationalNeffFactor_monic (degree : ℕ) (moments : ℕ → GaussianRational) :
    (rationalNeffFactor degree moments).Monic ∧ (rationalNeffFactor degree moments).natDegree
      = degree := by
  have h := neffRealFactor_monic_degree degree (fun j => GaussianRational.toComplex (moments j))
  rw [← rationalNeffFactor_map] at h
  refine ⟨?_, ?_⟩
  · have hlead := h.1.leadingCoeff
    rw [leadingCoeff_map] at hlead
    exact (Rat.castHom ℝ).injective (hlead.trans (map_one _).symm)
  · rw [natDegree_map_eq_of_injective (Rat.castHom ℝ).injective] at h
    exact h.2

/-- Coefficients of a monic polynomial with roots in the disc of radius `2^r`. -/
theorem factor_coeff_abs_le {E : ℚ[X]} (hE : E.Monic) (r : ℕ)
    (hroots : ∀ z : ℂ, ((E.map (Rat.castHom ℝ)).map Complex.ofRealHom).IsRoot z → ‖z‖ ≤ (2 : ℝ) ^ r)
    (j : ℕ) : |((E.coeff j : ℚ) : ℝ)| ≤ (2 : ℝ) ^ (r * E.natDegree) * (2 : ℝ) ^ E.natDegree := by
  let f : ℚ →+* ℂ := Complex.ofRealHom.comp (Rat.castHom ℝ)
  have hmap : E.map f = (E.map (Rat.castHom ℝ)).map Complex.ofRealHom := (Polynomial.map_map
    _ _ _).symm
  have h := coeff_le_of_roots_le (f := f) (B := (2 : ℝ) ^ r) j hE (IsAlgClosed.splits _)
    (fun z hz => hroots z (by rw [← hmap]; exact (mem_roots'.mp hz).2))
  have hn : ‖(E.map f).coeff j‖ = |((E.coeff j : ℚ) : ℝ)| := by
    rw [coeff_map]
    change ‖((((E.coeff j : ℚ) : ℝ)) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hn] at h
  refine h.trans ?_
  have h1 : ((2 : ℝ) ^ r) ^ (E.natDegree - j) ≤ (2 : ℝ) ^ (r * E.natDegree) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have h2 : ((E.natDegree.choose j : ℕ) : ℝ) ≤ (2 : ℝ) ^ E.natDegree := by
    exact_mod_cast Nat.choose_le_two_pow E.natDegree j
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

/-- The rounded numerators of a monic factor with bounded roots. -/
theorem factor_numerator_natAbs_lt {P : ℚ[X]} (prec r : ℕ)
    (hE : (roundPolynomialDyadic P prec).Monic)
    (hroots : ∀ z : ℂ, (((roundPolynomialDyadic P prec).map (Rat.castHom ℝ)).map
      Complex.ofRealHom).IsRoot z →
      ‖z‖ ≤ (2 : ℝ) ^ r) (j : ℕ) :
    (⌊(2 : ℚ) ^ prec * P.coeff j⌋).natAbs <
      2 ^ (prec + r * (roundPolynomialDyadic P prec).natDegree + (roundPolynomialDyadic P
        prec).natDegree + 1) := by
  set E := roundPolynomialDyadic P prec
  set n := E.natDegree
  have hb := factor_coeff_abs_le hE r hroots j
  have hc : (E.coeff j : ℚ) = (⌊(2 : ℚ) ^ prec * P.coeff j⌋ : ℚ) / (2 : ℚ) ^ prec := by
    rw [roundPolynomialDyadic_coeff, rationalDyadicFloor, mul_comm]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ prec := by positivity
  have ht : |((⌊(2 : ℚ) ^ prec * P.coeff j⌋ : ℤ) : ℝ)| ≤ (2 : ℝ) ^ (prec + r * n + n) := by
    have he : ((⌊(2 : ℚ) ^ prec * P.coeff j⌋ : ℤ) : ℝ) = (2 : ℝ) ^ prec * ((E.coeff j : ℚ)
      : ℝ) := by
      rw [hc]
      push_cast
      field_simp
    rw [he, abs_mul, abs_of_pos hpos, pow_add, pow_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left hb hpos.le
  have ht' : ((⌊(2 : ℚ) ^ prec * P.coeff j⌋).natAbs : ℝ) ≤ (2 : ℝ) ^ (prec + r * n + n) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact ht
  have hlt : (⌊(2 : ℚ) ^ prec * P.coeff j⌋).natAbs ≤ 2 ^ (prec + r * n + n) := by exact_mod_cast ht'
  calc _ ≤ 2 ^ (prec + r * n + n) := hlt
    _ < 2 ^ (prec + r * n + n + 1) := Nat.pow_lt_pow_right (by decide) (by omega)

end RelativizedClasses
