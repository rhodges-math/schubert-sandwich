import SchubertSandwich.PolynomialSystems.Elimination.CoefficientOrder
import SchubertSandwich.PolynomialSystems.Elimination.ResultantProjectiveRoots
import SchubertSandwich.PolynomialSystems.Elimination.AffineLimitHyperplanes
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Affine limits encoded by the first nonzero coefficient of a resultant -/

namespace PolynomialSystems

open MvPolynomial Filter Topology Set

variable {n d : ℕ}

/-- An affine limit of solutions as a strictly positive real parameter tends to zero.
The solutions themselves may be complex. -/
def AffineParameterLimit (F : Fin n → MvPolynomial (Fin n) (Polynomial ℂ)) (x : Fin n → ℂ) : Prop :=
  ∃ (t : ℕ → ℝ) (y : ℕ → Fin n → ℂ),
    (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 x) ∧
      ∀ k i, aeval (y k) (specializePolynomial (t k : ℂ) (F i)) = 0

private theorem specialize_parameter_factor {σ : Type*} (R Q : MvPolynomial σ (Polynomial ℂ))
    (k : ℕ) (h : R = C (Polynomial.X ^ k) * Q) (t : ℂ) :
    specializePolynomial t R = C (t ^ k) * specializePolynomial t Q := by
  rw [h]
  change map (Polynomial.evalRingHom t) (C (Polynomial.X ^ k) * Q) = _
  have hx : (Polynomial.evalRingHom t) Polynomial.X = t := Polynomial.eval_X
  rw [map_mul, map_C, map_pow, hx]
  rfl

private theorem continuous_fixedSecond {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X × Y → Z} (hf : Continuous f) (y : Y) : Continuous (fun x => f (x, y)) :=
  hf.comp (continuous_id.prodMk continuous_const)

private theorem continuous_evaluate_parameter {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ (Polynomial ℂ)) (u : σ → ℂ) :
    Continuous (fun t : ℂ => aeval u (specializePolynomial t P)) :=
  continuous_fixedSecond (continuous_specialized_aeval P) u

/-- The leading nonzero parameter coefficient of the resultant has one factor for
each limiting projective direction, with repetition. Its finite directions describe
exactly the affine limits. -/
theorem exists_leading_resultant_roots (F : Fin n → MvPolynomial (Fin n) (Polynomial ℂ))
    (hd : 0 < d) (hdegree : ∀ t i, (specializePolynomial t (F i)).totalDegree ≤ d)
    (hR : symbolicResultant F d ≠ 0) :
    ∃ (k : ℕ) (Q : MvPolynomial (Option (Fin n)) (Polynomial ℂ))
      (v : Fin (d ^ n) → Option (Fin n) → ℂ) (s : ℂ),
      symbolicResultant F d = C (Polynomial.X ^ k) * Q ∧ s ≠ 0 ∧
      (∀ i, ‖v i‖ = 1) ∧ specializePolynomial 0 Q = C s * ∏ i, projectiveLinear (v i) ∧
      ∀ x : Fin n → ℂ, AffineParameterLimit F x ↔ ∃ i,
        v i none ≠ 0 ∧ ∀ j, x j = v i (some j) / v i none := by
  obtain ⟨k, Q, heQ, hQ0, hhom⟩ := exists_parameter_order _ hR (symbolicResultant_degree F d)
  let R := symbolicResultant F d
  let q := fun t : ℂ => specializePolynomial t Q
  let fs := fun t i => specializePolynomial t (F i)
  have hspec (t : ℂ) : symbolicResultant (fs t) d = C (t ^ k) * q t := by
    have he := specialize_parameter_factor R Q k heQ t
    change map (Polynomial.evalRingHom t) (symbolicResultant F d) = _ at he
    rw [map_symbolicResultant] at he
    exact he
  have hqDegree : (q 0).IsHomogeneous (d ^ n) := hhom.map (Polynomial.evalRingHom 0)
  obtain ⟨u, hu⟩ : ∃ u : Option (Fin n) → ℂ, aeval u (q 0) ≠ 0 := by
    by_contra! h
    exact hQ0 (hqDegree.eq_zero_of_forall_eval_eq_zero h)
  let ts := fun m : ℕ => (1 : ℝ) / (m + 1)
  have hts : Tendsto ts atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have htc : Tendsto (fun m => (ts m : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto
      0).comp hts
  have hnear : ∀ᶠ m in atTop, aeval u (q (ts m : ℂ)) ≠ 0 :=
    (((continuous_evaluate_parameter Q u).tendsto 0).comp htc).eventually_ne hu
  obtain ⟨N, hN⟩ := eventually_atTop.mp hnear
  let t := fun m => ts (m + N)
  let tc := fun m => (t m : ℂ)
  have htpos (m : ℕ) : 0 < t m := div_pos zero_lt_one (by positivity)
  have ht : Tendsto t atTop (𝓝 0) := hts.comp (tendsto_add_atTop_nat N)
  have ht' : Tendsto tc atTop (𝓝 0) := htc.comp (tendsto_add_atTop_nat N)
  have htc0 (m : ℕ) : tc m ≠ 0 := by
    change (t m : ℂ) ≠ 0
    exact_mod_cast (htpos m).ne'
  have hqtc (m : ℕ) : q (tc m) ≠ 0 := by
    intro he
    exact hN (m + N) (Nat.le_add_left N m) (by change aeval u (q (tc m)) = 0; rw [he, map_zero])
  have hR0 (m : ℕ) : symbolicResultant (fs (tc m)) d ≠ 0 := by
    rw [hspec]
    exact mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ (htc0 m))) (hqtc m)
  have hfact (m : ℕ) : ∃ (w : Fin (d ^ n) → Option (Fin n) → ℂ) (a : ℂ),
      (∀ i, ‖w i‖ = 1) ∧ (∀ i j, aeval (w i) (homogenizeAt d (fs (tc m) j)) = 0) ∧
      q (tc m) = C a * ∏ i, projectiveLinear (w i) := by
    obtain ⟨w, a, _, hw, hz, hprod⟩ := exists_projective_resultant_factors
      (fs (tc m)) hd (hdegree _) (hR0 m)
    have hz₀ := pow_ne_zero k (htc0 m)
    refine ⟨w, (tc m ^ k)⁻¹ * a, hw, hz, ?_⟩
    have he : q (tc m) = C (tc m ^ k)⁻¹ * symbolicResultant (fs (tc m)) d := by
      rw [hspec, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hz₀, map_one, one_mul]
    rw [he, hprod, ← mul_assoc, ← map_mul]
  choose w a hw hwroot hwprod using hfact
  let S : Set (Fin (d ^ n) → Option (Fin n) → ℂ) := {v | ∀ i, ‖v i‖ = 1}
  have hS : IsCompact S := by
    simpa only [S, Metric.mem_sphere, dist_zero_right] using
      (isCompact_pi_infinite (fun _ : Fin (d ^ n) => isCompact_sphere (0 : Option (Fin n) → ℂ) 1))
  obtain ⟨v, hv, φ, hφ, hvlim⟩ := hS.tendsto_subseq hw
  have hv0 (i : Fin (d ^ n)) : v i ≠ 0 := by
    intro he
    exact zero_ne_one (by simpa only [he, norm_zero] using hv i)
  have htφ : Tendsto (tc ∘ φ) atTop (𝓝 0) := ht'.comp hφ.tendsto_atTop
  have hqφ (u : Option (Fin n) → ℂ) :
      Tendsto (fun m => aeval u (q (tc (φ m)))) atTop (𝓝 (aeval u (q 0))) :=
    ((continuous_evaluate_parameter Q u).tendsto 0).comp htφ
  have hcard : (q 0).IsHomogeneous (Fintype.card (Fin (d ^ n))) := by
    simpa only [Fintype.card_fin] using hqDegree
  obtain ⟨s, hs, hP⟩ := projective_factorization_of_limit (q 0) hcard hQ0
    (q ∘ tc ∘ φ) (a ∘ φ) (w ∘ φ) v hv0 hvlim hqφ (fun m => hwprod (φ m))
  refine ⟨k, Q, v, s, heQ, hs, hv, hP, fun x => ?_⟩
  constructor
  · rintro ⟨t', y, htpos', htlim', hylim, hyroot⟩
    let t'c := fun m => (t' m : ℂ)
    have htc' : Tendsto t'c atTop (𝓝 0) := by
      simpa only [t'c, Function.comp_def, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp htlim'
    have lift_ne (z : Fin n → ℂ) : projectiveLift 1 z ≠ 0 :=
      fun he => one_ne_zero (congrFun he none : (1 : ℂ) = 0)
    have hcover (u' : Option (Fin n) → ℂ) (hu' : aeval u' (projectiveLinear (projectiveLift 1 x))
      = 0) :
        ∃ i, aeval u' (projectiveLinear (v i)) = 0 := by
      have hz : aeval u' (q 0) = 0 := by
        apply aeval_eq_zero_of_affine_limit Q t'c 0 htc' y x hylim _ u' hu'
        filter_upwards [] with m u'' hu''
        have hroot (j : Fin n) :
            aeval (projectiveLift 1 (y m)) (homogenizeAt d (fs (t'c m) j)) = 0 := by
          rw [aeval_homogenizeAt_affine _ (hdegree _ _)]
          exact hyroot m j
        have h := aeval_resultant_zero_of_projective_root (fs (t'c m)) (hdegree _)
          (projectiveLift 1 (y m)) u'' (lift_ne _) hroot hu''
        have hne : t'c m ≠ 0 := by
          change (t' m : ℂ) ≠ 0
          exact_mod_cast (htpos' m).ne'
        rw [hspec, map_mul, aeval_C, Algebra.algebraMap_self_apply, mul_eq_zero] at h
        exact h.resolve_left (pow_ne_zero _ hne)
      rw [hP, map_mul, aeval_C, Algebra.algebraMap_self_apply, mul_eq_zero, map_prod] at hz
      obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp (hz.resolve_left hs)
      exact ⟨i, hi⟩
    obtain ⟨i, c, hc, he⟩ := exists_proportional_of_linear_cover (projectiveLift 1 x) v (lift_ne
      x) hv0 hcover
    have he₀ : v i none = c := by simpa using congrFun he none
    refine ⟨i, he₀ ▸ hc, fun j => ?_⟩
    rw [he₀, show v i (some j) = c * x j from congrFun he (some j), mul_comm c,
      mul_div_cancel_right₀ _ hc]
  · rintro ⟨i, hi, hxi⟩
    have hwlim : Tendsto (fun m => w (φ m) i) atTop (𝓝 (v i)) :=
      ((continuous_apply i).tendsto v).comp hvlim
    have hnear := (((continuous_apply none).tendsto (v i)).comp hwlim).eventually_ne hi
    obtain ⟨L, hL⟩ := eventually_atTop.mp hnear
    let χ := fun m => φ (m + L)
    have hχ : Tendsto χ atTop atTop := hφ.tendsto_atTop.comp (tendsto_add_atTop_nat L)
    have hden (m : ℕ) : w (χ m) i none ≠ 0 := hL _ (Nat.le_add_left L m)
    let y := fun m j => w (χ m) i (some j) / w (χ m) i none
    have hylim : Tendsto y atTop (𝓝 x) := by
      apply tendsto_pi_nhds.mpr
      intro j
      rw [hxi]
      have hsub := hwlim.comp (tendsto_add_atTop_nat L)
      exact (((continuous_apply (some j)).tendsto (v i)).comp hsub).div
        (((continuous_apply none).tendsto (v i)).comp hsub) hi
    refine ⟨t ∘ χ, y, fun m => htpos (χ m), ht.comp hχ, hylim, fun m j => ?_⟩
    exact (aeval_homogenizeAt_eq_zero_iff _ (hdegree _ _) _ (hden m)).mp (hwroot (χ m) i j)

end PolynomialSystems
