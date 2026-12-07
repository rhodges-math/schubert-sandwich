import SchubertSandwich.PolynomialSystems.Elimination.ProjectiveLinear
import SchubertSandwich.PolynomialSystems.Elimination.ResultantProjectionRatios

/-! # Reading the coordinates of separated affine points from a resultant -/

namespace PolynomialSystems

open MvPolynomial

variable {K ι σ : Type*}

/-- Hold the tail of the linear-form coefficients fixed and vary the first coordinate. -/
noncomputable def projectToUnivariate [CommRing K] (u : σ → K) :
    MvPolynomial (Option σ) K →ₐ[K] Polynomial K :=
  aeval (projectiveLift Polynomial.X (fun j => Polynomial.C (u j)))

/-- Changing coefficients commutes with specializing the linear projection. -/
theorem map_projectToUnivariate {L : Type*} [CommRing K] [CommRing L] (φ : K →+* L)
    (u : σ → K) (p : MvPolynomial (Option σ) K) :
    (projectToUnivariate u p).map φ = projectToUnivariate (φ ∘ u) (map φ p) := by
  let v := projectiveLift Polynomial.X (fun j => Polynomial.C (u j))
  let w := projectiveLift Polynomial.X (fun j => Polynomial.C (φ (u j)))
  let Φ := Polynomial.mapRingHom φ
  change Φ (eval₂Hom Polynomial.C v p) = eval₂Hom Polynomial.C w (map φ p)
  rw [map_eval₂Hom, eval₂Hom_map_hom]
  have hφ : Φ.comp Polynomial.C = Polynomial.C.comp φ := by
    apply RingHom.ext
    intro z
    change (Polynomial.C z).map φ = Polynomial.C (φ z)
    rw [Polynomial.map_C]
  have h : (fun i => Φ (v i)) = w := by
    funext i
    cases i with
    | none =>
      change Polynomial.X.map φ = Polynomial.X
      rw [Polynomial.map_X]
    | some i =>
      change (Polynomial.C (u i)).map φ = Polynomial.C (φ (u i))
      rw [Polynomial.map_C]
  rw [hφ, h]

variable [Field K] [Fintype ι] [Fintype σ]

/-- Each projective factor specializes to a univariate polynomial of degree at most one. -/
theorem projectToUnivariate_linear (u : σ → K) (v : Option σ → K) :
    projectToUnivariate u (projectiveLinear v) = Polynomial.C (v none) * Polynomial.X +
      Polynomial.C (∑ j, v (some j) * u j) := by
  rw [projectiveLinear, Fintype.sum_option]
  simp only [projectToUnivariate, map_add, map_mul, aeval_C, Polynomial.algebraMap_eq,
    aeval_X, projectiveLift_none, projectiveLift_some, map_sum]

/-- A factor with nonzero chart coordinate is its affine normalization times that
coordinate. -/
theorem projectiveLinear_normalize {v : Option σ → K} (hv : v none ≠ 0) :
    projectiveLinear v = C (v none) * projectiveLinear
      (projectiveLift 1 (fun j => v (some j) / v none)) := by
  conv_lhs => rw [projectiveLift_affine_eq _ hv]
  exact projectiveLinear_scale _ _

private theorem pderiv_projectiveLinear (v : Option σ → K) (j : σ) :
    pderiv (some j) (projectiveLinear v) = C (v (some j)) := by
  classical
  rw [projectiveLinear, map_sum, Finset.sum_eq_single (some j)]
  · simp [pderiv_X]
  · intro i _ hi
    simp [pderiv_X, hi]
  · simp

/-- At a root of the projected resultant, if the projected values separate distinct
affine points, all vanishing factors normalize to the same linear form. The first
nonzero coefficient and the partial Taylor coefficient then recover that point. -/
theorem projected_resultant_coordinates [CharZero K] (u x : σ → K) (t : K)
    (ht : t = -(∑ j, x j * u j)) (v : ι → Option σ → K) (s : K) (hs : s ≠ 0)
    (hvanish : ∃ i, (projectToUnivariate u (projectiveLinear (v i))).eval t = 0)
    (hmatch : ∀ i, (projectToUnivariate u (projectiveLinear (v i))).eval t = 0 →
      v i none ≠ 0 ∧ ∀ j, v i (some j) / v i none = x j) :
    let R := C s * ∏ i, projectiveLinear (v i)
    ∃ m : ℕ, m < Fintype.card ι ∧
      (∀ j < m + 1, (Polynomial.taylor t (projectToUnivariate u R)).coeff j = 0) ∧
      (Polynomial.taylor t (projectToUnivariate u R)).coeff (m + 1) ≠ 0 ∧
      ∀ j : σ, (Polynomial.taylor t (projectToUnivariate u (pderiv (some j) R))).coeff m /
        ((↑(m + 1) : K) * (Polynomial.taylor t (projectToUnivariate u R)).coeff (m + 1)) = x j := by
  classical
  let L := projectiveLinear (projectiveLift 1 x)
  let W := fun i => (projectToUnivariate u (projectiveLinear (v i))).eval t = 0
  let S := Finset.univ.filter W
  let H := C (s * (∏ i ∈ S, v i none)) * ∏ i ∈ Finset.univ.filter (fun i => ¬ W i),
    projectiveLinear (v i)
  let R := C s * ∏ i, projectiveLinear (v i)
  have hL : projectToUnivariate u L = Polynomial.X - Polynomial.C t := by
    rw [projectToUnivariate_linear]
    simp only [projectiveLift_none, projectiveLift_some, map_one, one_mul, ht, map_neg,
      sub_neg_eq_add]
  have hH : (projectToUnivariate u H).eval t ≠ 0 := by
    have hp : (∏ i ∈ S, v i none) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi =>
      (hmatch i (Finset.mem_filter.mp hi).2).1
    have hC (a : K) : projectToUnivariate u (C a) = Polynomial.C a := by
      exact (projectToUnivariate u).commutes a
    rw [show H = _ from rfl, map_mul, hC,
      Polynomial.eval_mul, Polynomial.eval_C, map_prod, Polynomial.eval_prod]
    refine mul_ne_zero (mul_ne_zero hs hp) (Finset.prod_ne_zero_iff.mpr fun i hi => ?_)
    exact (Finset.mem_filter.mp hi).2
  have hexp : R = L ^ S.card * H := by
    have hfactor (i : ι) (hi : i ∈ S) : projectiveLinear (v i) = C (v i none) * L := by
      have h := hmatch i (Finset.mem_filter.mp hi).2
      have htail : (fun j => v i (some j) / v i none) = x := funext h.2
      rw [projectiveLinear_normalize h.1, htail]
    have hsubset : (∏ i ∈ S, projectiveLinear (v i)) = C (∏ i ∈ S, v i none) * L ^ S.card := by
      calc
        _ = ∏ i ∈ S, C (v i none) * L := Finset.prod_congr rfl hfactor
        _ = _ := by rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_const]
    change C s * (∏ i, projectiveLinear (v i)) = _
    rw [← Finset.prod_filter_mul_prod_filter_not _ W, hsubset]
    unfold H
    rw [map_mul]
    ac_rfl
  have hpos : 0 < S.card := by
    obtain ⟨i, hi⟩ := hvanish
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hcard : S.card ≤ Fintype.card ι := Finset.card_le_univ _
  let m := S.card - 1
  have he : m + 1 = S.card := Nat.sub_add_cancel hpos
  change ∃ m : ℕ, _ ∧ _ ∧ _ ∧ _
  have hR : R = L ^ (m + 1) * H := by rw [he, hexp]
  refine ⟨m, by omega, ?_, ?_, ?_⟩
  · intro j hj
    change (Polynomial.taylor t (projectToUnivariate u R)).coeff j = 0
    rw [hR, map_mul, map_pow, hL]
    exact taylorCoeff_shift_power_low _ _ hj
  · change (Polynomial.taylor t (projectToUnivariate u R)).coeff (m + 1) ≠ 0
    rw [hR, map_mul, map_pow, hL, taylorCoeff_shift_power]
    exact hH
  · intro j
    change (Polynomial.taylor t (projectToUnivariate u (pderiv (some j) R))).coeff m /
      ((↑(m + 1) : K) * (Polynomial.taylor t (projectToUnivariate u R)).coeff (m + 1)) = x j
    rw [hR]
    exact (resultantCoordinate_ratio (projectToUnivariate u) L H (some j) t (x j) m hL
      (pderiv_projectiveLinear _ j) hH).2

end PolynomialSystems
