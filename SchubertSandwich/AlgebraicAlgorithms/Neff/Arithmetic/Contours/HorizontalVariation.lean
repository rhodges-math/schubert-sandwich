
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Contours.TriangleVariation
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Contours.HorizontalArgument
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-! # A lower cluster forces a large drop in the horizontal Sturm variation -/

namespace PolynomialSystems

open Complex Polynomial Finset
open scoped Polynomial BigOperators

private theorem arctan_le_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  have h := monotone_of_deriv_nonneg (f := fun y : ℝ => y - Real.arctan y)
    (differentiable_id.sub Real.differentiable_arctan) (fun y => by
      have hder : deriv (fun x : ℝ => x - Real.arctan x) y = 1 - 1 / (1 + y ^ 2) :=
        ((hasDerivAt_id' y).sub (Real.hasDerivAt_arctan y)).deriv
      rw [hder]
      apply sub_nonneg.mpr
      exact (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg y]))
  have hle := h hx
  simpa using hle

/-- A real horizontal segment uses the component polynomials with their original argument. -/
theorem horizontalSturmVariation_arg_change {ι : Type*} [Fintype ι] {q : ℂ[X]}
    (roots : ι → ℂ) (lead : ℂ) (hlead : lead ≠ 0)
    (hfac : q = C lead * ∏ i, (X - C (roots i)))
    (a b : ℝ) (hnoReal : ∀ i, (roots i).im ≠ 0) :
    let u := componentPolynomial q false
    let v := neffSturmSecond u (componentPolynomial q true)
    Real.pi * ((sturmVariation u v b : ℝ) - sturmVariation u v a) =
      (∑ i, (((b : ℂ) - roots i) / ((a : ℂ) - roots i)).arg) -
        argModPi (q.eval b) + argModPi (q.eval a) := by
  let parameter := fun t : ℝ => a + (b - a) * t
  have hpoint (t : ℝ) : (parameter t : ℂ) = contourPoint a b t := by
    simp only [parameter, contourPoint, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub]
    ring
  have havoid (i : ι) : ContourAvoids a b (roots i) := by
    intro t _ h
    rw [← hpoint] at h
    have hi := congrArg Complex.im h
    exact hnoReal i ((Complex.ofReal_im _).symm.trans hi).symm
  let z := fun t : ℝ => q.eval (t : ℂ)
  have hz : Continuous z := q.continuous.comp Complex.continuous_ofReal
  have hc : Continuous parameter := by unfold parameter; fun_prop
  have hr (t : ℝ) : (z t).re = (componentPolynomial q false).eval t := by
    simp [z, componentPolynomial_eval]
  have hi (t : ℝ) : (z t).im = (componentPolynomial q true).eval t := by
    simp [z, componentPolynomial_eval]
  have h := sturmVariation_arg_change_of_param roots lead hlead hfac a b havoid
    (componentPolynomial q false) (componentPolynomial q true) z hz parameter hc hr hi
    (fun t _ => congrArg (Polynomial.eval · q) (hpoint t))
  have hp₀ : parameter 0 = a := by simp [parameter]
  have hp₁ : parameter 1 = b := by dsimp [parameter]; ring
  rwa [hp₀, hp₁] at h

private theorem horizontalArgument_sum_le {ι : Type*} [Fintype ι] (roots : ι → ℂ)
    {n : ℕ} (hn : 0 < n) {a b : ℝ} (hab : a ≤ b) (good : Finset ι)
    (hNonreal : ∀ i, (roots i).im ≠ 0)
    (hgood : ∀ i ∈ good, (roots i).im < 0 ∧
      -(roots i).im ≤ (n : ℝ)⁻¹ * ((roots i).re - a) ∧
      -(roots i).im ≤ (n : ℝ)⁻¹ * (b - (roots i).re))
    (hcap : 2 * (Finset.univ.filter fun i => 0 < (roots i).im).card + good.card ≤ n) :
    (∑ i, (((b : ℂ) - roots i) / ((a : ℂ) - roots i)).arg) ≤
      2 + ((n : ℝ) - 3 * good.card) * Real.pi / 2 := by
  classical
  let upper := Finset.univ.filter fun i => 0 < (roots i).im
  let s := (n : ℝ)⁻¹
  let angle := fun i => (((b : ℂ) - roots i) / ((a : ℂ) - roots i)).arg
  have hnp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : 0 < s := inv_pos.mpr hnp
  have hsum : (∑ i, angle i) ≤
      (good.card : ℝ) * (-(Real.pi - 2 * Real.arctan s)) + (upper.card : ℝ) * Real.pi := by
    calc
      _ ≤ ∑ i : ι, ((if i ∈ good then -(Real.pi - 2 * Real.arctan s) else 0) +
          (if i ∈ upper then Real.pi else 0)) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : i ∈ good
        · obtain ⟨hh, hl, hr⟩ := hgood i hi
          have hni : i ∉ upper := by simp [upper, hh.not_gt]
          simpa [hi, hni, angle] using horizontalArgument_drop_of_triangle hs hh hl hr
        · by_cases hup : i ∈ upper
          · simp [hi, hup, angle, arg_le_pi]
          · have him : (roots i).im < 0 :=
              lt_of_le_of_ne (le_of_not_gt (by simpa [upper] using hup)) (hNonreal i)
            simpa [hi, hup, angle] using horizontalArgument_le_zero_of_below hab him
      _ = _ := by
        rw [Finset.sum_add_distrib]
        simp [nsmul_eq_mul]
        ring
  have hcap' : 2 * (upper.card : ℝ) + good.card ≤ n := by exact_mod_cast hcap
  have hweighted := mul_le_mul_of_nonneg_right hcap' Real.pi_pos.le
  have hgc : (good.card : ℝ) ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) upper.card]
  have hArc0 : 0 ≤ Real.arctan s := Real.arctan_nonneg.mpr hs.le
  have hArc : (good.card : ℝ) * Real.arctan s ≤ 1 := calc
    _ ≤ (n : ℝ) * s := mul_le_mul hgc (arctan_le_of_nonneg hs.le) hArc0 hnp.le
    _ = _ := mul_inv_cancel₀ hnp.ne'
  linarith [hsum, hweighted, hArc]

/-- The angular estimate for the symmetric horizontal shift in Neff's splitting step.
A possible boundary root removed from the cluster is covered by the quota `good.card + 1`. -/
theorem large_horizontalSturmVariation_drop {ι : Type*} [Fintype ι] {q : ℂ[X]}
    (roots : ι → ℂ) (lead : ℂ) (hlead : lead ≠ 0)
    (hfac : q = C lead * ∏ i, (X - C (roots i))) {n : ℕ} (hn : 21 ≤ n)
    {a b : ℝ} (hab : a ≤ b) (good : Finset ι)
    (hnoReal : ∀ i, (roots i).im ≠ 0)
    (hgood : ∀ i ∈ good, (roots i).im < 0 ∧
      -(roots i).im ≤ (n : ℝ)⁻¹ * ((roots i).re - a) ∧
      -(roots i).im ≤ (n : ℝ)⁻¹ * (b - (roots i).re))
    (hquota : 11 * n ≤ 12 * (good.card + 1))
    (hcap : 2 * (Finset.univ.filter fun i => 0 < (roots i).im).card + good.card ≤ n) :
    let u := componentPolynomial q false
    let v := neffSturmSecond u (componentPolynomial q true)
    n + 5 < 2 * (sturmVariation u v a - sturmVariation u v b) := by
  let u := componentPolynomial q false
  let v := neffSturmSecond u (componentPolynomial q true)
  let Va := sturmVariation u v a
  let Vb := sturmVariation u v b
  change _ < 2 * (Va - Vb)
  have hchange := horizontalSturmVariation_arg_change roots lead hlead hfac a b hnoReal
  change Real.pi * ((Vb : ℝ) - Va) = _ at hchange
  have hbound := horizontalArgument_sum_le roots (by omega : 0 < n) hab good hnoReal hgood hcap
  have harg₁ := (abs_le.mp (abs_argModPi_le_pi_div_two (q.eval (a : ℂ)))).2
  have harg₂ := (abs_le.mp (abs_argModPi_le_pi_div_two (q.eval (b : ℂ)))).1
  have hmass : (2 * n + 10 : ℕ) ≤ 3 * good.card := by omega
  have hmass' : 2 * (n : ℝ) + 10 ≤ 3 * good.card := by exact_mod_cast hmass
  have hweighted := mul_le_mul_of_nonneg_right hmass' Real.pi_pos.le
  have hdrop : (n : ℝ) + 5 < 2 * ((Va : ℝ) - Vb) := by
    apply (mul_lt_mul_iff_of_pos_left Real.pi_pos).mp
    linarith [Real.pi_gt_three]
  have hdrop' : (n : ℤ) + 5 < 2 * ((Va : ℤ) - Vb) := by exact_mod_cast hdrop
  omega

end PolynomialSystems
