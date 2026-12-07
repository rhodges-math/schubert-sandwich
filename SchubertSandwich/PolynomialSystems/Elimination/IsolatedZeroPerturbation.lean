import SchubertSandwich.PolynomialSystems.SimpleRoots
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact

/-! # Critical points near isolated zeros of a nonnegative polynomial -/

namespace PolynomialSystems

open MvPolynomial Set Filter Topology

variable {σ : Type*} [Fintype σ]

private theorem exists_isolated_zero_ball (f : (σ → ℝ) → ℝ) {x : σ → ℝ}
    (hfinite : {z | f z = 0}.Finite) :
    ∃ r > 0, ∀ y ∈ Metric.ball x r, f y = 0 → y = x := by
  let others := {z | f z = 0} \ {x}
  have hclosed : IsClosed others := (hfinite.sdiff : others.Finite).isClosed
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl x (by simp [others])
  refine ⟨r, hr, fun y hy hz => ?_⟩
  by_contra hne
  exact (hsub hy) ⟨hz, hne⟩

/-- A small mixture with a function nonpositive at the isolated zero has a local
minimum in every prescribed neighborhood of that zero. -/
theorem exists_localMin_near_isolated_zero {f g : (σ → ℝ) → ℝ} {x : σ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hnonneg : ∀ y, 0 ≤ f y)
    (hx : f x = 0) (hgx : g x ≤ 0) (hfinite : {y | f y = 0}.Finite) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ e ∈ Ioo 0 δ, ∃ y ∈ Metric.ball x r,
      IsLocalMin (fun z => (1 - e) * f z + e * g z) y := by
  obtain ⟨r₀, hr₀, hzero⟩ := exists_isolated_zero_ball f hfinite (x := x)
  let a := min r r₀ / 2
  have ha : 0 < a := half_pos (lt_min hr hr₀)
  have har : a < r := (half_lt_self (lt_min hr hr₀)).trans_le (min_le_left _ _)
  have har₀ : a < r₀ := (half_lt_self (lt_min hr hr₀)).trans_le (min_le_right _ _)
  have hfpos (z : σ → ℝ) (hz : z ∈ Metric.sphere x a) : 0 < f z := by
    apply lt_of_le_of_ne (hnonneg z)
    intro he
    have hzx := hzero z (by rw [Metric.mem_ball, Metric.mem_sphere.mp hz]; exact har₀) he.symm
    have hv := Metric.mem_sphere.mp hz
    rw [hzx, dist_self] at hv
    exact ha.ne' hv.symm
  obtain ⟨c, hc, hcl⟩ := (isCompact_sphere x a).exists_forall_le' hf.continuousOn hfpos
  have hxC : x ∈ Metric.closedBall x a := Metric.mem_closedBall_self ha.le
  obtain ⟨w, _, hw⟩ := (isCompact_closedBall x a).exists_isMaxOn ⟨x, hxC⟩ hg.abs.continuousOn
  let M := |g w|
  have hM : 0 ≤ M := abs_nonneg _
  let δ := min (1 / 2) (c / (2 * (M + 1)))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hc (by positivity))
  refine ⟨δ, hδ, fun e he => ?_⟩
  have he0 := he.1
  have hehalf : e < 1 / 2 := he.2.trans_le (min_le_left _ _)
  have hbound : e * (2 * (M + 1)) < c :=
    (lt_div_iff₀ (by positivity)).mp (he.2.trans_le (min_le_right _ _))
  let F := fun z => (1 - e) * f z + e * g z
  have hF : Continuous F := (continuous_const.mul hf).add (continuous_const.mul hg)
  have hFx : F x ≤ 0 := by
    dsimp only [F]
    rw [hx, mul_zero, zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos he0.le hgx
  have hFb (z : σ → ℝ) (hz : z ∈ Metric.sphere x a) : 0 < F z := by
    have hc' := hcl z hz
    have hzC : z ∈ Metric.closedBall x a := Metric.sphere_subset_closedBall hz
    have hgz : -M ≤ g z := (neg_le_neg (hw hzC)).trans (neg_abs_le _)
    have hlo : c / 2 ≤ (1 - e) * f z := by
      calc
        c / 2 = (1 / 2) * c := by ring
        _ ≤ (1 - e) * f z := mul_le_mul (by linarith) hc' hc.le (by linarith)
    have hneg := mul_le_mul_of_nonneg_left hgz he0.le
    change 0 < (1 - e) * f z + e * g z
    nlinarith
  obtain ⟨y, hy, hmin⟩ := (isCompact_closedBall x a).exists_isMinOn ⟨x, hxC⟩ hF.continuousOn
  have hy' : y ∈ Metric.ball x a := by
    apply Metric.mem_ball.mpr (lt_of_le_of_ne (Metric.mem_closedBall.mp hy) ?_)
    intro hdist
    exact (not_le_of_gt (hFb y (Metric.mem_sphere.mpr hdist))) ((hmin hxC).trans hFx)
  refine ⟨y, Metric.mem_ball.mpr ((Metric.mem_ball.mp hy').trans har), hmin.isLocalMin ?_⟩
  exact Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hy') Metric.ball_subset_closedBall

/-- At a local minimum all coordinate partial derivatives of the polynomial vanish. -/
theorem aeval_pderiv_eq_zero_of_localMin (p : MvPolynomial σ ℝ) (x : σ → ℝ)
    (hx : IsLocalMin (fun z => aeval z p) x) (i : σ) : aeval x (pderiv i p) = 0 := by
  classical
  have h := hx.hasFDerivAt_eq_zero (aeval_hasStrictFDerivAt p x).hasFDerivAt
  have he := congrArg (fun L : (σ → ℝ) →L[ℝ] ℝ => L (Pi.single i 1)) h
  simpa [evalDerivative_apply, Pi.single_apply, mul_ite] using he

end PolynomialSystems
