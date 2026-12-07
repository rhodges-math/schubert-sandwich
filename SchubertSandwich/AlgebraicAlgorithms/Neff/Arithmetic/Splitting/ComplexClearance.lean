
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Splitting.ClearanceMove
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Clearance from the nonreal roots of a real polynomial -/

namespace PolynomialSystems

open Complex Polynomial
open scoped Polynomial ComplexConjugate

/-- The complexification of a real polynomial commutes with conjugation. -/
theorem eval_realPolynomial_conj (p : ℝ[X]) (z : ℂ) :
    (p.map Complex.ofRealHom).eval (conj z) = conj ((p.map Complex.ofRealHom).eval z) := by
  have hf (r : ℝ) : Complex.ofRealHom r = (r : ℂ) := rfl
  simp only [eval_map, eval₂_eq_sum_range, hf, map_sum, map_mul, map_pow, Complex.conj_ofReal]

private theorem eval_realPolynomial_ofReal (p : ℝ[X]) (t : ℝ) :
    (p.map Complex.ofRealHom).eval (t : ℂ) = (↑(p.eval t) : ℂ) := by
  change (p.map Complex.ofRealHom).eval (Complex.ofRealHom t) = Complex.ofRealHom (p.eval t)
  exact Polynomial.eval_map_apply (p := p) Complex.ofRealHom t

private theorem norm_sub_conj_eq_twice_abs_im (z : ℂ) : ‖z - conj z‖ = 2 * |z.im| := by
  have h : z - conj z = (↑(2 * z.im) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [Complex.mul_re]
    · simp [Complex.mul_im]
      ring
  rw [h, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Real clearance and separation of conjugate pairs ensure complex clearance. -/
theorem neffComplexClearance_of_realClear {p : ℝ[X]} {x δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s : ℂ, (p.map Complex.ofRealHom).eval r = 0 →
      (p.map Complex.ofRealHom).eval s = 0 → r ≠ s → 3 * δ < ‖r - s‖)
    (hreal : ∀ t : ℝ, p.eval t = 0 → δ < |x - t|)
    {root : ℂ} (hroot : (p.map Complex.ofRealHom).eval root = 0) :
    δ < ‖(x : ℂ) - root‖ := by
  by_cases hr : root.im = 0
  · have he : (root.re : ℂ) = root := Complex.ext (by simp) (by simp [hr])
    have hroot' : p.eval root.re = 0 := by
      rw [← he, eval_realPolynomial_ofReal] at hroot
      exact_mod_cast hroot
    rw [← he, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hreal _ hroot'
  · have hc : (p.map Complex.ofRealHom).eval (conj root) = 0 := by
      rw [eval_realPolynomial_conj, hroot, map_zero]
    have hn : root ≠ conj root := by
      intro he
      have hi := congrArg Complex.im he
      rw [Complex.conj_im] at hi
      exact hr (by linarith)
    have hdist := hsep root (conj root) hroot hc hn
    rw [norm_sub_conj_eq_twice_abs_im] at hdist
    have hi := Complex.abs_im_le_norm ((x : ℂ) - root)
    simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] at hi
    linarith

/-- Real roots are handled by the sign tests and conjugate pairs by separation. -/
theorem moveSplittingPoint_clears_complexRoots {p : ℝ[X]} (hp : IsCoprime p p.derivative)
    {x δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s : ℂ, (p.map Complex.ofRealHom).eval r = 0 →
      (p.map Complex.ofRealHom).eval s = 0 → r ≠ s → 3 * δ < ‖r - s‖)
    {root : ℂ} (hroot : (p.map Complex.ofRealHom).eval root = 0) :
    δ < ‖(moveSplittingPoint p x δ : ℂ) - root‖ := by
  refine neffComplexClearance_of_realClear hδ hsep ?_ hroot
  intro t ht
  have hsepReal (r s : ℝ) (heval : p.eval r = 0) (heval' : p.eval s = 0)
      (hn : r ≠ s) : 3 * δ < |r - s| := by
    have h := hsep (r : ℂ) (s : ℂ)
      (by simp [eval_realPolynomial_ofReal, heval]) (by simp [eval_realPolynomial_ofReal, heval'])
      (fun h => hn (Complex.ofReal_injective h))
    simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using h
  exact moveSplittingPoint_clears_realRoots hp hδ hsepReal ht

end PolynomialSystems
