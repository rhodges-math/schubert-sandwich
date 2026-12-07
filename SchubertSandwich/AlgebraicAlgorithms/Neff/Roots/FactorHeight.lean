import SchubertSandwich.AlgebraicAlgorithms.Neff.Roots.FactorDenominator
import SchubertSandwich.AlgebraicAlgorithms.Neff.Roots.RootEnumeration
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Moment.Budget
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Newton.Stability

/-! # Uniform heights of factors in a balanced derivative tree -/

namespace PolynomialSystems

open Complex Polynomial Finset
open scoped Polynomial BigOperators

/-- Bound the coefficients of a monic polynomial through its bounded roots
and the elementary symmetric values. -/
theorem norm_monicCoeff_le_of_rootBound {q : ℂ[X]} (hq : q.Monic) {degree radius : ℕ}
    (hdegree : q.natDegree ≤ degree)
    (hroot : ∀ t, q.IsRoot t → ‖t‖ ≤ (2 : ℝ) ^ radius) (i : ℕ) :
    ‖q.coeff i‖ ≤ (2 : ℝ) ^ ((degree + radius * degree + 1) * degree) := by
  let n := q.natDegree
  let roots := complexRootEnumeration q
  let bits := degree + radius * degree
  let B := (2 : ℝ) ^ bits
  by_cases hi : i ≤ n
  · let j := n - i
    have hj : j ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact Nat.sub_le _ _
    have he := monic_factor_coeff_newton roots (rootPowerSum roots) j hj (fun _ _ _ => rfl)
    have hindex : Fintype.card (Fin n) - j = i := by rw [Fintype.card_fin]; dsimp [j]; omega
    rw [hindex, ← complexRootEnumeration_factor hq] at he
    rw [he, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hcoeff := norm_newtonElementary_le (rootPowerSum roots) (B := B) (by positivity) j
      (fun k _ hk => norm_rootPowerSum_le_pow roots (by simpa only [Fintype.card_fin] using hdegree)
        (hk.trans ((Nat.sub_le _ _).trans hdegree))
        (fun i => hroot _ (complexRootEnumeration_isRoot hq.ne_zero i)))
    refine hcoeff.trans ?_
    have hB : B + 1 ≤ (2 : ℝ) ^ (bits + 1) := by
      rw [pow_succ]
      have hone : 1 ≤ B := one_le_pow₀ (by norm_num)
      change B + 1 ≤ B * 2
      linarith
    rw [pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hB _).trans
      (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) ((Nat.sub_le _ _).trans hdegree))
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hi), norm_zero]
    positivity

/-- The Cauchy radius and input width give a common bit bound for the
integral numerators of all monic factors. -/
def integerMonicFactorCoefficientBits (degree width : ℕ) : ℕ :=
  width + (degree + (width + 1) * degree + 1) * degree

/-- Every intermediate monic factor admits the original leading coefficient
as denominator, with a polynomial bit bound on all integer numerators. -/
theorem exists_integralMonicMultiple_bounded (p : ℤ[X]) (hp : p ≠ 0) {q : ℚ[X]}
    (hq : q.Monic) (hdvd : q ∣ p.map (Int.castRingHom ℚ)) {degree radius leadBits : ℕ}
    (hdegree : p.natDegree ≤ degree)
    (hlead : |(p.leadingCoeff : ℝ)| ≤ (2 : ℝ) ^ leadBits)
    (hroot : ∀ t : ℂ, (p.map (Int.castRingHom ℂ)).IsRoot t → ‖t‖ ≤ (2 : ℝ) ^ radius) :
    ∃ g : ℤ[X], g.map (Int.castRingHom ℚ) = C (p.leadingCoeff : ℚ) * q ∧
      ∀ i, |(g.coeff i : ℝ)| ≤ (2 : ℝ) ^
        (leadBits + (degree + radius * degree + 1) * degree) := by
  let f := Rat.castHom ℂ
  let Q := q.map f
  let P := p.map (Int.castRingHom ℂ)
  have hP : (p.map (Int.castRingHom ℚ)).map f = P := by
    rw [Polynomial.map_map]
    congr 1
  have hdiv : Q ∣ P := hP ▸ Polynomial.map_dvd f hdvd
  have hf : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have hPdegree : P.natDegree = p.natDegree := natDegree_map_eq_of_injective hf p
  have hdeg : Q.natDegree ≤ degree :=
    (natDegree_le_of_dvd hdiv ((Polynomial.map_ne_zero_iff hf).mpr hp)).trans
      (hPdegree.le.trans hdegree)
  have hqr (t : ℂ) (ht : Q.IsRoot t) : ‖t‖ ≤ (2 : ℝ) ^ radius := by
    obtain ⟨r, hr⟩ := hdiv
    apply hroot
    change P.eval t = 0
    rw [hr, eval_mul, show Q.eval t = 0 from ht, zero_mul]
  obtain ⟨g, hg⟩ := exists_integral_monicFactorMultiple p hq hdvd
  refine ⟨g, hg, fun i => ?_⟩
  have hcoeff := norm_monicCoeff_le_of_rootBound (hq.map f) hdeg hqr i
  have he := congrArg (fun r : ℚ[X] => (r.map f).coeff i) hg
  simp only [coeff_map, coeff_C_mul, map_mul] at he
  have he' : (g.coeff i : ℂ) = (p.leadingCoeff : ℂ) * Q.coeff i := by
    change (↑((g.coeff i : ℚ)) : ℂ) =
      (↑((p.leadingCoeff : ℚ)) : ℂ) * ((q.coeff i : ℚ) : ℂ) at he
    simpa only [Q, coeff_map, f, Rat.coe_castHom, Rat.cast_intCast] using he
  have hh := congrArg norm he'
  rw [norm_mul, Complex.norm_intCast, Complex.norm_intCast] at hh
  rw [hh, pow_add]
  exact mul_le_mul hlead hcoeff (norm_nonneg _) (by positivity)

end PolynomialSystems
