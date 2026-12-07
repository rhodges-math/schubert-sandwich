
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Newton.Stability

/-! # Recovery of the approximate monic factor from the moments -/

namespace PolynomialSystems

open Complex Polynomial Finset
open scoped Polynomial BigOperators

/-- Reconstruct the lower coefficients through Newton's equations and make
the leading coefficient exactly one. -/
noncomputable def neffRealFactor (degree : ℕ) (moments : ℕ → ℂ) : ℝ[X] :=
  X ^ degree + ∑ j ∈ range degree,
    monomial j (((-1 : ℂ) ^ (degree - j) * newtonElementary moments (degree - j)).re)

private theorem neffRealFactor_lowerCoeff {degree j : ℕ} (hj : j < degree) (moments : ℕ → ℂ) :
    (neffRealFactor degree moments).coeff j =
      ((-1 : ℂ) ^ (degree - j) * newtonElementary moments (degree - j)).re := by
  simp only [neffRealFactor, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_monomial]
  rw [ite_eq_right hj.ne, zero_add, Finset.sum_eq_single j]
  · simp
  · intro i _ h
    simp [h]
  · exact fun h => (h (Finset.mem_range.mpr hj)).elim

private theorem neffRealFactor_upperCoeff {degree j : ℕ} (hj : degree ≤ j) (moments : ℕ → ℂ) :
    (neffRealFactor degree moments).coeff j = if j = degree then 1 else 0 := by
  simp only [neffRealFactor, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_monomial]
  have hsum :
      (∑ i ∈ range degree,
        if i = j then ((-1 : ℂ) ^ (degree - i) * newtonElementary moments (degree - i)).re
          else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have h := Finset.mem_range.mp hi
    simp [show i ≠ j by omega]
  rw [hsum, add_zero, eq_comm]

/-- The factor's assigned degree cannot change during coefficient rounding. -/
theorem neffRealFactor_monic_degree (degree : ℕ) (moments : ℕ → ℂ) :
    (neffRealFactor degree moments).Monic ∧ (neffRealFactor degree moments).natDegree = degree := by
  have htop : (neffRealFactor degree moments).coeff degree = 1 := by
    rw [neffRealFactor_upperCoeff le_rfl]
    simp
  have hdeg : (neffRealFactor degree moments).natDegree = degree := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rw [htop]; exact one_ne_zero)
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [neffRealFactor_upperCoeff hj.le]
    simp [hj.ne']
  exact ⟨by rw [Monic, leadingCoeff, hdeg, htop], hdeg⟩

/-- The exactly monic recovery has coefficient errors controlled by the
moment error, when the target factor has real coefficients. -/
theorem neffRealFactor_coeff_error {ι : Type*} [Fintype ι] (roots : ι → ℂ)
    (moments : ℕ → ℂ) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hactual : ∀ j, 0 < j → j ≤ Fintype.card ι → ‖rootPowerSum roots j‖ ≤ B)
    (happrox : ∀ j, 0 < j → j ≤ Fintype.card ι → ‖moments j‖ ≤ B)
    (herror : ∀ j, 0 < j → j ≤ Fintype.card ι → ‖moments j - rootPowerSum roots j‖ ≤ ε)
    (hreal : ∀ j, (((∏ i, (X - C (roots i))).coeff j) : ℂ).im = 0) (k : ℕ) :
    let degree := Fintype.card ι
    ‖((neffRealFactor degree moments).map Complex.ofRealHom).coeff k -
      (∏ i, (X - C (roots i))).coeff k‖ ≤ (degree : ℝ) * (B + 1) ^ degree * ε := by
  let degree := Fintype.card ι
  let target := ∏ i, (X - C (roots i))
  let p := neffRealFactor degree moments
  change ‖(p.map Complex.ofRealHom).coeff k - target.coeff k‖ ≤ _
  rw [coeff_map]
  have hdeg : target.natDegree = degree := by
    dsimp [target]
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (roots i)]
    simp [degree]
  have htarget : target.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  by_cases hk : k < degree
  · have hn : degree - k ≤ Fintype.card ι := Nat.sub_le _ _
    have hidx : Fintype.card ι - (degree - k) = k := by dsimp [degree] at hk ⊢; omega
    have hcoeff := monic_factor_coeff_newton roots (rootPowerSum roots) (degree - k)
      hn (fun _ _ _ => rfl)
    rw [hidx] at hcoeff
    have hc : (target.coeff k : ℂ) =
        (↑(((-1 : ℂ) ^ (degree - k) * newtonElementary (rootPowerSum roots) (degree - k)).re)
          : ℂ) := by
      apply Complex.ext
      · simpa using congrArg Complex.re hcoeff
      · simp [target, hreal]
    rw [hc, neffRealFactor_lowerCoeff hk]
    rw [show ∀ t : ℝ, Complex.ofRealHom t = (t : ℂ) from fun _ => rfl]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← Complex.sub_re, ← mul_sub]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    refine (norm_newtonElementary_sub_le moments (rootPowerSum roots) hB hε (degree - k)
      (fun j hj h => happrox j hj (h.trans hn)) (fun j hj h => hactual j hj (h.trans hn))
      (fun j hj h => herror j hj (h.trans hn))).trans ?_
    have hcast : (degree - k : ℕ) ≤ degree := Nat.sub_le _ _
    apply mul_le_mul_of_nonneg_right _ hε
    exact mul_le_mul (by exact_mod_cast hcast) (pow_le_pow_right₀ (by linarith) hcast)
      (by positivity) (by positivity)
  · have hk' : degree ≤ k := le_of_not_gt hk
    rw [neffRealFactor_upperCoeff hk']
    have ht : target.coeff k = if k = degree then 1 else 0 := by
      split_ifs with he
      · rw [he, ← hdeg, coeff_natDegree, htarget.leadingCoeff]
      · exact coeff_eq_zero_of_natDegree_lt (hdeg ▸ lt_of_le_of_ne hk' (Ne.symm he))
    rw [ht]
    split_ifs <;> simp <;> positivity

end PolynomialSystems
