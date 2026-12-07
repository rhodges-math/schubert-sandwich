import SchubertSandwich.PolynomialSystems.Elimination.RegularResultantFactors
import SchubertSandwich.PolynomialSystems.Elimination.ProjectiveLinear

/-! # Unit projective coordinates for the regular resultant factors -/

namespace PolynomialSystems

open MvPolynomial

private theorem optionEquivLeft_projectiveLinear_lift {n : ℕ} (x : Fin n → ℂ) :
    optionEquivLeft ℂ (Fin n) (projectiveLinear (projectiveLift 1 x)) =
      Polynomial.X + Polynomial.C (affineLinearTail x) := by
  rw [projectiveLinear, Fintype.sum_option]
  simp only [projectiveLift_none, projectiveLift_some, map_one, one_mul, map_add,
    optionEquivLeft_X_none, map_sum, map_mul, optionEquivLeft_C, optionEquivLeft_X_some,
    affineLinearTail]

private theorem norm_smul_inv_norm {σ : Type*} [Fintype σ] {v : σ → ℂ} (hv : v ≠ 0) :
    ‖fun i => (((‖v‖)⁻¹ : ℝ) : ℂ) * v i‖ = 1 := by
  change ‖((‖v‖⁻¹ : ℝ) : ℂ) • v‖ = 1
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg
    v)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- The full regular root set gives one factor per root, each with unit projective
coordinates. -/
theorem exists_regular_projective_product {n d : ℕ} (hd : 0 < d)
    (f : Fin n → MvPolynomial (Fin n) ℂ) (hf : ∀ i, (f i).totalDegree ≤ d)
    (hR : symbolicResultant f d ≠ 0) (hcard : Nat.card (affineZeroSet f) = d ^ n) :
    ∃ (v : Fin (d ^ n) → Option (Fin n) → ℂ) (s : ℂ),
      (∀ i, ‖v i‖ = 1) ∧ (∀ i j, aeval (v i) (homogenizeAt d (f j)) = 0) ∧
      symbolicResultant f d = C s * ∏ i, projectiveLinear (v i) := by
  classical
  let : Finite (affineZeroSet f) := Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero n hd.ne')
  have hY : (affineZeroSet f).Finite := Set.toFinite _
  let : Fintype (affineZeroSet f) := hY.fintype
  let E := Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans hcard)
  let y : Fin (d ^ n) → Option (Fin n) → ℂ := fun i => projectiveLift 1 (E.symm i).val
  have hy (i : Fin (d ^ n)) : y i ≠ 0 := by
    intro h
    exact one_ne_zero (congrFun h none : (1 : ℂ) = 0)
  let c : Fin (d ^ n) → ℂ := fun i => (((‖y i‖)⁻¹ : ℝ) : ℂ)
  have hc (i : Fin (d ^ n)) : c i ≠ 0 := by
    change (((‖y i‖)⁻¹ : ℝ) : ℂ) ≠ 0
    exact_mod_cast inv_ne_zero (norm_ne_zero_iff.mpr (hy i))
  let v := fun i j => c i * y i j
  obtain ⟨s₀, _, hprod⟩ := regular_resultant_factors f d hf hR hY hcard
  have hprod' : symbolicResultant f d = C s₀ * ∏ i, projectiveLinear (y i) := by
    apply (optionEquivLeft ℂ (Fin n)).injective
    rw [hprod, map_mul, map_prod, optionEquivLeft_C]
    congr 1
    have he := Fintype.prod_equiv E
      (fun x : affineZeroSet f => Polynomial.X + Polynomial.C (affineLinearTail x.val))
      (fun i => optionEquivLeft ℂ (Fin n) (projectiveLinear (y i)))
    apply he
    intro x
    rw [show y (E x) = projectiveLift 1 x.val by simp [y], optionEquivLeft_projectiveLinear_lift]
  have hscale : (∏ i, projectiveLinear (v i)) = C (∏ i, c i) * ∏ i, projectiveLinear (y i) := by
    simp only [v, projectiveLinear_scale, Finset.prod_mul_distrib, map_prod]
  have hcn : (∏ i, c i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hc i
  refine ⟨v, s₀ / ∏ i, c i, fun i => norm_smul_inv_norm (hy i), fun i j => ?_, ?_⟩
  · change aeval (fun k => c i * y i k) (homogenizeAt d (f j)) = 0
    rw [aeval_homogeneous_scale (homogenizeAt_isHomogeneous _ _)]
    change c i ^ d * aeval (projectiveLift 1 (E.symm i).val) (homogenizeAt d (f j)) = 0
    rw [aeval_homogenizeAt_affine _ (hf j), (E.symm i).property j, mul_zero]
  · rw [hprod', hscale, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hcn]

end PolynomialSystems
