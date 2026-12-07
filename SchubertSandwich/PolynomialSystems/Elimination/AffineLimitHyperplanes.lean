import SchubertSandwich.PolynomialSystems.Elimination.ProjectiveLinear
import SchubertSandwich.PolynomialSystems.Elimination.CoefficientParameter

/-! # Affine limits give projective hyperplanes in a limiting polynomial -/

namespace PolynomialSystems

open MvPolynomial Filter Topology

variable {σ : Type*} [Fintype σ]

/-- If the successive polynomials vanish on hyperplanes with converging affine
normals, the polynomial at the limiting parameter vanishes on the limiting hyperplane. -/
theorem aeval_eq_zero_of_affine_limit (q : MvPolynomial (Option σ) (Polynomial ℂ))
    {α : Type*} {l : Filter α} [l.NeBot] (s : α → ℂ) (s₀ : ℂ) (hs : Tendsto s l (𝓝 s₀))
    (x : α → σ → ℂ) (x₀ : σ → ℂ) (hx : Tendsto x l (𝓝 x₀))
    (hz : ∀ᶠ a in l, ∀ u : Option σ → ℂ,
      aeval u (projectiveLinear (projectiveLift 1 (x a))) = 0 →
      aeval u (specializePolynomial (s a) q) = 0)
    (u : Option σ → ℂ) (hu : aeval u (projectiveLinear (projectiveLift 1 x₀)) = 0) :
    aeval u (specializePolynomial s₀ q) = 0 := by
  have hsum (a : σ → ℂ) : aeval (projectiveLift (-(∑ j, a j * u (some j))) (fun j => u (some j)))
      (projectiveLinear (projectiveLift 1 a)) = 0 := by
    rw [aeval_projectiveLinear, Fintype.sum_option]
    simp only [projectiveLift_none, projectiveLift_some, one_mul, neg_add_cancel]
  let assign : (σ → ℂ) → (Option σ → ℂ) :=
    fun a => projectiveLift (-(∑ j, a j * u (some j))) (fun j => u (some j))
  have he : assign x₀ = u := by
    funext j
    cases j with
    | none =>
      rw [aeval_projectiveLinear, Fintype.sum_option] at hu
      simp only [projectiveLift_none, projectiveLift_some, one_mul] at hu
      exact (eq_neg_of_add_eq_zero_left hu).symm
    | some j => rfl
  have hcont : Continuous assign := by
    apply continuous_pi
    intro j
    cases j with
    | none =>
      change Continuous (fun a : σ → ℂ => -(∑ j, a j * u (some j)))
      apply Continuous.neg
      apply continuous_finsetSum _
      intro k _
      exact (continuous_apply k).mul continuous_const
    | some j => exact continuous_const
  have hlim := ((continuous_specialized_aeval q).tendsto (s₀, assign x₀)).comp
    (hs.prodMk_nhds ((hcont.tendsto x₀).comp hx))
  rw [he] at hlim
  apply tendsto_nhds_unique hlim
  apply tendsto_const_nhds.congr'
  filter_upwards [hz] with a ha
  exact (ha _ (hsum (x a))).symm

end PolynomialSystems
