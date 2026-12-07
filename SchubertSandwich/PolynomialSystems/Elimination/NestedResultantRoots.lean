import SchubertSandwich.PolynomialSystems.Elimination.LeadingResultantRoots
import SchubertSandwich.PolynomialSystems.Elimination.NestedParameterOrder
import SchubertSandwich.PolynomialSystems.Elimination.ParameterOrderUnique
import SchubertSandwich.PolynomialSystems.Elimination.LimitAffineFactors

/-! # Resultant factors at successive parameter limits -/

namespace PolynomialSystems

open MvPolynomial Filter Set Topology

variable {n d : ℕ}

private theorem specialize_inner_mul_power {σ : Type*} (r : MvPolynomial σ (Polynomial ℂ))
    (j : ℕ) (t : ℂ) :
    specializePolynomial t (C (Polynomial.X ^ j) * r) = C (t ^ j) * specializePolynomial t r := by
  change map (Polynomial.evalRingHom t) (C (Polynomial.X ^ j) * r) = _
  have hx : Polynomial.evalRingHom t Polynomial.X = t := Polynomial.eval_X
  rw [map_mul, map_C, map_pow, hx]
  rfl

private theorem zero_on_affine_hyperplane_of_factor {σ : Type*} {ι : Type*}
    [Fintype σ] [Fintype ι] (v : ι → Option σ → ℂ) (i : ι) (x : σ → ℂ)
    (h₀ : v i none ≠ 0) (hx : ∀ j, x j = v i (some j) / v i none)
    (u : Option σ → ℂ) (hu : aeval u (projectiveLinear (projectiveLift 1 x)) = 0) :
    aeval u (∏ i', projectiveLinear (v i')) = 0 := by
  have hv : v i = v i none • projectiveLift 1 x := by
    funext j
    cases j with
    | none => simp
    | some j =>
      change v i (some j) = v i none * x j
      rw [hx, ← mul_div_assoc, mul_comm (v i none), mul_div_cancel_right₀ _ h₀]
  have he : aeval u (projectiveLinear (v i)) = 0 := by
    rw [aeval_projectiveLinear] at hu
    rw [hv, aeval_projectiveLinear]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hu, mul_zero]
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) he

/-- The first nonzero resultant coefficient in each of the two parameters
has a projective factor for every successive limit of affine roots. -/
theorem exists_nested_resultant_roots (F : Fin n → MvPolynomial (Fin n)
    (Polynomial (Polynomial ℂ))) (hd : 0 < d)
    (hDegree : ∀ t s i,
      (specializePolynomial s (specializeInnerParameter t (F i))).totalDegree ≤ d)
    (hR : symbolicResultant F d ≠ 0) :
    ∃ (k j : ℕ) (P : MvPolynomial (Option (Fin n)) (Polynomial (Polynomial ℂ)))
      (Q : MvPolynomial (Option (Fin n)) (Polynomial ℂ)) (bad : Set ℂ)
      (v : Fin (d ^ n) → Option (Fin n) → ℂ) (a : ℂ),
      bad.Finite ∧ symbolicResultant F d = C (Polynomial.X ^ k) * P ∧
      map (Polynomial.evalRingHom 0) P = C (Polynomial.X ^ j) * Q ∧
      a ≠ 0 ∧ (∀ i, ‖v i‖ = 1) ∧ specializePolynomial 0 Q = C a * ∏ i, projectiveLinear (v i) ∧
      ∀ (t : ℕ → ℂ) (x : Fin n → ℂ) (y : ℕ → Fin n → ℂ),
        (∀ m, t m ∉ bad ∧ t m ≠ 0) → Tendsto t atTop (𝓝 0) → Tendsto y atTop (𝓝 x) →
        (∀ m, AffineParameterLimit (fun i => specializeInnerParameter (t m) (F i)) (y m)) →
        ∃ i, v i none ≠ 0 ∧ ∀ l, x l = v i (some l) / v i none := by
  obtain ⟨k, j, P, Q, bad, hP, hQ, hQD, hQ₀, hBad, hOrder⟩ :=
    exists_nested_parameter_orders _ hR (symbolicResultant_degree F d)
  let domain := badᶜ ∩ ({0}ᶜ : Set ℂ)
  have hBad' := hBad.union (finite_singleton (0 : ℂ))
  have hDense : Dense domain := by
    have hDomain : domain = (bad ∪ {0})ᶜ := by ext s; simp [domain, and_comm]
    rw [hDomain]
    exact hBad'.countable.dense_compl ℝ
  obtain ⟨t, ht, htlim⟩ := mem_closure_iff_seq_limit.mp (hDense (0 : ℂ))
  have ht' (m : ℕ) : t m ∉ bad ∧ t m ≠ 0 := ht m
  have hStage (s : ℂ) (hs : s ∉ bad ∧ s ≠ 0) :
      ∃ (w : Fin (d ^ n) → Option (Fin n) → ℂ) (c : ℂ),
        (∀ i, ‖w i‖ = 1) ∧ specializePolynomial s Q = C c * ∏ i, projectiveLinear (w i) ∧
        ∀ x, AffineParameterLimit (fun i => specializeInnerParameter s (F i)) x →
          ∃ i, w i none ≠ 0 ∧ ∀ l, x l = w i (some l) / w i none := by
    let f := fun i => specializeInnerParameter s (F i)
    let q := specializeInnerParameter s P
    have h₀ : specializePolynomial 0 q ≠ 0 := (hOrder s hs.1).2
    have hF : symbolicResultant f d = C (Polynomial.X ^ k) * q := by
      rw [← (hOrder s hs.1).1]
      exact (map_symbolicResultant (Polynomial.mapRingHom (Polynomial.evalRingHom s)) F d).symm
    have hR₀ : symbolicResultant f d ≠ 0 := by
      rw [hF]
      exact mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ Polynomial.X_ne_zero))
        (fun hz => h₀ (hz ▸ map_zero _))
    obtain ⟨b, r, w, c, he, hc, hw, hprod, hlim⟩ :=
      exists_leading_resultant_roots f hd (hDegree s) hR₀
    have hr₀ : specializePolynomial 0 r ≠ 0 := by
      rw [hprod]
      exact mul_ne_zero (C_ne_zero.mpr hc) (Finset.prod_ne_zero_iff.mpr (fun i _ =>
        projectiveLinear_ne_zero (fun hz =>
          zero_ne_one (by simpa only [hz, norm_zero] using (hw i)))))
    obtain ⟨_, hqr⟩ := parameter_order_unique h₀ hr₀ (hF.symm.trans he)
    have heval : specializePolynomial 0 q = C (s ^ j) * specializePolynomial s Q := by
      rw [specialize_inner_outer_zero, hQ, specialize_inner_mul_power]
    refine ⟨w, (s ^ j)⁻¹ * c, hw, ?_, fun x hx => (hlim x).mp hx⟩
    rw [← hqr] at hprod
    have hscale : specializePolynomial s Q = C (s ^ j)⁻¹ * specializePolynomial 0 q := by
      rw [heval, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hs.2), map_one, one_mul]
    rw [hscale, hprod, ← mul_assoc, ← map_mul]
  choose w c hw hprod _ using fun m => hStage (t m) (ht' m)
  have hDegreeQ : Q.IsHomogeneous (Fintype.card (Fin (d ^ n))) := by
    simpa only [Fintype.card_fin] using hQD
  obtain ⟨v, a, ha, hv, hvprod⟩ := exists_limit_unit_factors Q hDegreeQ hQ₀ t htlim w c hw hprod
  have hv₀ (i : Fin (d ^ n)) : v i ≠ 0 := by
    intro hz
    exact zero_ne_one (by simpa only [hz, norm_zero] using hv i)
  refine ⟨k, j, P, Q, bad, v, a, hBad, hP, hQ, ha, hv, hvprod, fun s x y hs hsl hyl hRoots => ?_⟩
  apply affine_limit_member_of_factorization Q v a ha hv₀ hvprod s hsl y x hyl
  intro m u hu
  obtain ⟨w', c', _, hp', hroot⟩ := hStage (s m) (hs m)
  obtain ⟨i, hi, hiy⟩ := hroot (y m) (hRoots m)
  rw [hp', map_mul, zero_on_affine_hyperplane_of_factor w' i (y m) hi hiy u hu, mul_zero]

end PolynomialSystems
