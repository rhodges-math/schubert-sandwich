import SchubertSandwich.PolynomialSystems.Elimination.ProjectiveFactorLimit
import SchubertSandwich.PolynomialSystems.Elimination.AffineLimitHyperplanes
import SchubertSandwich.PolynomialSystems.Elimination.ProjectiveLinearCover

/-! # Compact projective factors preserve convergent affine samples -/

namespace PolynomialSystems

open MvPolynomial Filter Set Topology

variable {σ ι : Type*} [Fintype σ] [Fintype ι]

omit [Fintype σ] in
private theorem projectiveLift_one_ne_zero (z : σ → ℂ) : projectiveLift 1 z ≠ 0 :=
  fun h => one_ne_zero (congrFun h none : (1 : ℂ) = 0)

private theorem exists_unit_factor_subsequence (w : ℕ → ι → Option σ → ℂ)
    (hw : ∀ k i, ‖w k i‖ = 1) :
    ∃ (v : ι → Option σ → ℂ) (φ : ℕ → ℕ),
      (∀ i, ‖v i‖ = 1) ∧ StrictMono φ ∧ Tendsto (w ∘ φ) atTop (𝓝 v) := by
  let S : Set (ι → Option σ → ℂ) := {v | ∀ i, ‖v i‖ = 1}
  have hS : IsCompact S := by
    simpa only [S, Metric.mem_sphere, dist_zero_right] using
      (isCompact_pi_infinite (fun _ : ι => isCompact_sphere (0 : Option σ → ℂ) 1))
  obtain ⟨v, hv, φ, hφ, hvlim⟩ := hS.tendsto_subseq hw
  exact ⟨v, φ, hv, hφ, hvlim⟩

private theorem tendsto_eval_specialization (P : MvPolynomial (Option σ) (Polynomial ℂ))
    (t : ℕ → ℂ) (ht : Tendsto t atTop (𝓝 0)) (u : Option σ → ℂ) :
    Tendsto (fun k => aeval u (specializePolynomial (t k) P)) atTop
      (𝓝 (aeval u (specializePolynomial 0 P))) := by
  let f : ℂ × (Option σ → ℂ) → ℂ := fun h => aeval h.2 (specializePolynomial h.1 P)
  have hf : Continuous f := continuous_specialized_aeval P
  have hlim : Tendsto (fun k => (t k, u)) atTop (𝓝 ((0 : ℂ), u)) :=
    ht.prodMk_nhds tendsto_const_nhds
  change Tendsto (fun k => f (t k, u)) atTop (𝓝 (f (0, u)))
  exact (hf.tendsto ((0 : ℂ), u)).comp hlim

/-- A continuous parameter specialization of products of a fixed number of linear
forms has the same factorization at any nonzero limit. -/
theorem exists_limit_unit_factors (P : MvPolynomial (Option σ) (Polynomial ℂ))
    (hP : P.IsHomogeneous (Fintype.card ι)) (hP₀ : specializePolynomial 0 P ≠ 0)
    (t : ℕ → ℂ) (ht : Tendsto t atTop (𝓝 0))
    (w : ℕ → ι → Option σ → ℂ) (c : ℕ → ℂ) (hw : ∀ k i, ‖w k i‖ = 1)
    (he : ∀ k, specializePolynomial (t k) P = C (c k) * ∏ i, projectiveLinear (w k i)) :
    ∃ (v : ι → Option σ → ℂ) (a : ℂ), a ≠ 0 ∧ (∀ i, ‖v i‖ = 1) ∧
      specializePolynomial 0 P = C a * ∏ i, projectiveLinear (v i) := by
  obtain ⟨v, φ, hv, hφ, hvlim⟩ := exists_unit_factor_subsequence w hw
  have hv₀ (i : ι) : v i ≠ 0 := by
    intro hz
    exact zero_ne_one (by simpa only [hz, norm_zero] using hv i)
  let F := fun k => specializePolynomial ((t ∘ φ) k) P
  have hdeg : (specializePolynomial 0 P).IsHomogeneous (Fintype.card ι) :=
    hP.map (Polynomial.evalRingHom 0)
  have hEval (u : Option σ → ℂ) :
      Tendsto (fun k => aeval u (F k)) atTop (𝓝 (aeval u (specializePolynomial 0 P))) :=
    tendsto_eval_specialization P (t ∘ φ) (ht.comp hφ.tendsto_atTop) u
  have hEq (k : ℕ) : F k = C ((c ∘ φ) k) * ∏ i, projectiveLinear ((w ∘ φ) k i) := he (φ k)
  obtain ⟨a, ha, hprod⟩ := projective_factorization_of_limit (specializePolynomial 0 P)
    hdeg hP₀ F (c ∘ φ) (w ∘ φ) v hv₀ hvlim hEval hEq
  refine ⟨v, a, ha, hv, ?_⟩
  exact hprod

/-- Convergent affine samples whose hyperplanes vanish along the family occur
as finite directions in the limiting factorization. -/
theorem affine_limit_member_of_factorization (P : MvPolynomial (Option σ) (Polynomial ℂ))
    (v : ι → Option σ → ℂ) (a : ℂ) (ha : a ≠ 0) (hv : ∀ i, v i ≠ 0)
    (hprod : specializePolynomial 0 P = C a * ∏ i, projectiveLinear (v i))
    (s : ℕ → ℂ) (hs : Tendsto s atTop (𝓝 0)) (z : ℕ → σ → ℂ) (x : σ → ℂ)
    (hz : Tendsto z atTop (𝓝 x))
    (hvz : ∀ k (u : Option σ → ℂ), aeval u (projectiveLinear (projectiveLift 1 (z k))) = 0 →
      aeval u (specializePolynomial (s k) P) = 0) :
    ∃ i, v i none ≠ 0 ∧ ∀ j, x j = v i (some j) / v i none := by
  have hCover (u : Option σ → ℂ) (hu : aeval u (projectiveLinear (projectiveLift 1 x)) = 0) :
      ∃ i, aeval u (projectiveLinear (v i)) = 0 := by
    have h := aeval_eq_zero_of_affine_limit P s 0 hs z x hz
      (Filter.Eventually.of_forall hvz) u hu
    rw [hprod, map_mul, aeval_C, Algebra.algebraMap_self_apply, map_prod, mul_eq_zero] at h
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp (h.resolve_left ha)
    exact ⟨i, hi⟩
  obtain ⟨i, b, hb, hi⟩ := exists_proportional_of_linear_cover
    (projectiveLift 1 x) v (projectiveLift_one_ne_zero x) hv hCover
  have hn : v i none = b := by simpa using congrFun hi none
  refine ⟨i, hn ▸ hb, fun j => ?_⟩
  rw [hn, show v i (some j) = b * x j from congrFun hi (some j), mul_comm b, mul_div_cancel_right₀
    _ hb]

end PolynomialSystems
