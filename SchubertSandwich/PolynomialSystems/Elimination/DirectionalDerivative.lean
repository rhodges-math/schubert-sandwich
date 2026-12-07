import SchubertSandwich.PolynomialSystems.SimpleRoots
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Signs of polynomial variations in a fixed direction -/

namespace PolynomialSystems

open MvPolynomial Filter Set Topology

variable {σ : Type*} [Fintype σ]

private theorem hasDerivAt_aeval_line (p : MvPolynomial σ ℝ) (x v : σ → ℝ) :
    HasDerivAt (fun t : ℝ => aeval (x + t • v) p) (evalDerivative p x v) 0 := by
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hp := (aeval_hasStrictFDerivAt p (x + (0 : ℝ) • v)).hasFDerivAt
  simpa only [zero_smul, add_zero, Function.comp_def] using hp.comp_hasDerivAt 0 hl

/-- A strictly positive directional derivative gives strictly larger values
throughout a sufficiently small right neighborhood. -/
theorem eventually_aeval_line_gt (p : MvPolynomial σ ℝ) (x v : σ → ℝ)
    (hp : 0 < evalDerivative p x v) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), aeval x p < aeval (x + t • v) p := by
  have h := (hasDerivAt_aeval_line p x v).tendsto_slope_zero_right
  have hs := h.eventually (Ioi_mem_nhds hp)
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), hs] with t ht hval
  have ht0 : 0 < t := ht
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at hval
  exact sub_pos.mp (pos_of_mul_pos_right hval (inv_nonneg.mpr ht0.le))

/-- A strictly negative directional derivative gives strictly smaller values
throughout a sufficiently small right neighborhood. -/
theorem eventually_aeval_line_lt (p : MvPolynomial σ ℝ) (x v : σ → ℝ)
    (hp : evalDerivative p x v < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), aeval (x + t • v) p < aeval x p := by
  have h := (hasDerivAt_aeval_line p x v).tendsto_slope_zero_right
  have hs := h.eventually_lt_const hp
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), hs] with t ht hval
  have ht0 : 0 < t := ht
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at hval
  exact sub_neg.mp (neg_of_mul_neg_right hval (inv_nonneg.mpr ht0.le))

end PolynomialSystems
