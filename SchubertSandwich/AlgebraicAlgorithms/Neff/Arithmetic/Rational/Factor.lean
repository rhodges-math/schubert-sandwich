
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Newton.Matrix
import SchubertSandwich.AlgebraicAlgorithms.Neff.Roots.FactorReconstruction
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Rational.TaylorPanel
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.DyadicCoefficientRounding

/-! # Exact rational recovery followed by dyadic coefficient rounding -/

namespace PolynomialSystems

open Polynomial Finset
open scoped Polynomial BigOperators

/-- Use the real coordinate of each determinant coefficient, with an exact monic top. -/
noncomputable def rationalNeffFactor (degree : ℕ) (moments : ℕ → GaussianRational) : ℚ[X] :=
  let coeff := (newtonCoefficientMatrix moments degree).cramer (fun i => if i.val = 0 then 1 else 0)
  X ^ degree + ∑ i ∈ range degree,
    monomial i (((-1 : GaussianRational) ^ (degree - i) *
      coeff ⟨degree - i, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩).re)

/-- The rational matrix factor embeds into the analytic recovered factor. -/
theorem rationalNeffFactor_map (degree : ℕ) (moments : ℕ → GaussianRational) :
    (rationalNeffFactor degree moments).map (Rat.castHom ℝ) =
      neffRealFactor degree (fun i => GaussianRational.toComplex (moments i)) := by
  dsimp only [rationalNeffFactor, neffRealFactor]
  rw [newtonCoefficientMatrix_cramer]
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sum, map_X, map_monomial]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  change (↑(((-1 : GaussianRational) ^ (degree - i) *
      newtonElementary moments (degree - i)).re) : ℝ) = _
  rw [← GaussianRational.toComplex_re, map_mul, map_pow, map_neg, map_one, newtonElementary_map]

/-- The integer recovery and rounding keep the assigned degree exactly. -/
theorem rationalNeffFactor_monic_degree (degree : ℕ) (moments : ℕ → GaussianRational)
    (precision : ℕ) :
    let p := roundPolynomialDyadic (rationalNeffFactor degree moments) precision
    p.Monic ∧ p.natDegree = degree := by
  let p := rationalNeffFactor degree moments
  have h := neffRealFactor_monic_degree degree (fun j => GaussianRational.toComplex (moments j))
  rw [← rationalNeffFactor_map] at h
  have hmonic : p.Monic := by
    have hlead := h.1.leadingCoeff
    rw [leadingCoeff_map] at hlead
    exact (Rat.castHom ℝ).injective (hlead.trans (map_one _).symm)
  have hdegree : p.natDegree = degree := by
    rw [natDegree_map_eq_of_injective (Rat.castHom ℝ).injective] at h
    exact h.2
  obtain ⟨hm, hd⟩ := roundPolynomialDyadic_monic_degree hmonic precision
  exact ⟨hm, hd.trans hdegree⟩

/-- The rounded factor differs from its target by the Newton stability bound
plus the final dyadic grid spacing. -/
theorem rationalNeffFactor_coeff_error {ι : Type*} [Fintype ι] (roots : ι → ℂ)
    (moments : ℕ → GaussianRational) (precision : ℕ) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (htarget : ∀ j, 0 < j → j ≤ Fintype.card ι → ‖rootPowerSum roots j‖ ≤ B)
    (happrox : ∀ j, 0 < j → j ≤ Fintype.card ι → ‖GaussianRational.toComplex (moments j)‖ ≤ B)
    (herror : ∀ j, 0 < j → j ≤ Fintype.card ι →
      ‖GaussianRational.toComplex (moments j) - rootPowerSum roots j‖ ≤ ε)
    (hreal : ∀ j, ((∏ i, (X - C (roots i))).coeff j).im = 0) (k : ℕ) :
    let d := Fintype.card ι
    let p := roundPolynomialDyadic (rationalNeffFactor d moments) precision
    ‖((p.map (Rat.castHom ℝ)).map Complex.ofRealHom).coeff k -
      (∏ i, (X - C (roots i))).coeff k‖ ≤
      (1 / 2 : ℝ) ^ precision + (d : ℝ) * (B + 1) ^ d * ε := by
  let d := Fintype.card ι
  let p := rationalNeffFactor d moments
  let q := roundPolynomialDyadic p precision
  let target := (∏ i, (X - C (roots i))).coeff k
  let base := ((p.map (Rat.castHom ℝ)).map Complex.ofRealHom).coeff k
  let approx := ((q.map (Rat.castHom ℝ)).map Complex.ofRealHom).coeff k
  have hb : ‖base - target‖ ≤ (d : ℝ) * (B + 1) ^ d * ε := by
    change ‖((p.map (Rat.castHom ℝ)).map Complex.ofRealHom).coeff k - target‖ ≤ _
    rw [show p = rationalNeffFactor d moments from rfl, rationalNeffFactor_map]
    exact neffRealFactor_coeff_error roots (fun j => GaussianRational.toComplex (moments j))
      hB hε htarget happrox herror hreal k
  have he : ‖approx - base‖ ≤ (1 / 2 : ℝ) ^ precision := by
    change ‖((q.map (Rat.castHom ℝ)).map Complex.ofRealHom).coeff k -
      ((p.map (Rat.castHom ℝ)).map Complex.ofRealHom).coeff k‖ ≤ _
    simp only [coeff_map]
    change ‖(↑(q.coeff k : ℝ) : ℂ) - (↑(p.coeff k : ℝ) : ℂ)‖ ≤ _
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact (roundPolynomialDyadic_coeff p precision k).symm ▸ rationalDyadicFloor_error precision
      (p.coeff k)
  have h := norm_add_le (approx - base) (base - target)
  rw [sub_add_sub_cancel] at h
  exact h.trans (add_le_add he hb)

end PolynomialSystems
