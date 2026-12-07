import SchubertSandwich.AlgebraicAlgorithms.Neff.Roots.RootMatching
import SchubertSandwich.AlgebraicAlgorithms.Neff.Roots.RootEnumeration
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Panel.Budget

/-! # Matching an enclosed factor to its rounded rational approximation -/

namespace PolynomialSystems

open Complex Polynomial Finset
open scoped Polynomial BigOperators

/-- The common coefficient budget gives a strict root matching for any child
degree. -/
theorem NeffPanelBudget.matchRoundedFactor {ι : Type*} [Fintype ι] (source : ι → ℂ)
    (b : NeffPanelBudget) {q : ℂ[X]} (hq : q.Monic) (hdegree : q.natDegree = Fintype.card ι)
    (hsize : Fintype.card ι ≤ b.degree)
    (hbound : ∀ i, ‖source i‖ ≤ (2 : ℝ) ^ b.radiusBits)
    (hsep : ∀ i j, i ≠ j → 2 * (1 / 2 : ℝ) ^ b.matchingBits ≤ ‖source i - source j‖)
    (hcoeff : ∀ j, ‖q.coeff j - (∏ i, (X - C (source i))).coeff j‖ ≤
        (1 / 2 : ℝ) ^ b.coefficientBits) :
    ∃ f : ι ≃ Fin q.natDegree, ∀ i,
      ‖source i - complexRootEnumeration q (f i)‖ < (1 / 2 : ℝ) ^ b.matchingBits := by
  let n := Fintype.card ι
  let e := Fintype.equivFin ι
  let g := finCongr hdegree.symm
  let first := fun i : Fin n => source (e.symm i)
  let second := fun i : Fin n => complexRootEnumeration q (g i)
  let p := ∏ i, (X - C (source i))
  let E := (1 / 2 : ℝ) ^ (n * (b.radiusBits + b.matchingBits + 1) + 2)
  have hp : p.natDegree ≤ n := by simp [p, n]
  have hpRoot (i : Fin n) : p.IsRoot (first i) := by
    change p.eval (source (e.symm i)) = 0
    rw [show p = ∏ i, (X - C (source i)) from rfl, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (e.symm i)) (by simp)
  have hqprod : q = ∏ i, (X - C (second i)) := by
    exact (complexRootEnumeration_factor hq).trans
      (g.prod_comp (fun i => X - C (complexRootEnumeration q i))).symm
  have hlarge : (1 / 2 : ℝ) ^ b.coefficientBits ≤ E := by
    apply (pow_le_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).mpr
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hsize) _
  have hc (i : ℕ) (_hi : i ≤ n) : ‖p.coeff i - q.coeff i‖ ≤ E := by
    rw [norm_sub_rev]
    exact (hcoeff i).trans hlarge
  have hs (i j : Fin n) (h : i ≠ j) :
      2 * (1 / 2 : ℝ) ^ b.matchingBits ≤ ‖first i - first j‖ :=
    hsep (e.symm i) (e.symm j) (fun he => h (e.symm.injective he))
  have hsmall : (↑(n + 1) : ℝ) * (E * ((2 : ℝ) ^ b.radiusBits) ^ n) <
      ((1 / 2 : ℝ) ^ b.matchingBits) ^ n := by
    simpa only [Nat.cast_succ, E] using neffFactorPrecision_small n b.radiusBits b.matchingBits
  obtain ⟨m, hm⟩ := match_roots_of_small_coefficient_change p q n first second hp
    hdegree.le hpRoot hqprod (one_le_pow₀ (by norm_num)) (by positivity : 0 ≤ E)
    (by positivity : (0 : ℝ) < (1 / 2) ^ b.matchingBits) (fun i => hbound (e.symm i)) hc
    hsmall hs
  refine ⟨e.trans (m.trans g), fun i => ?_⟩
  simpa only [first, second, Equiv.symm_apply_apply, Equiv.trans_apply] using hm (e i)

end PolynomialSystems
