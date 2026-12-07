
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Roots.LineRoots
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Contours.ReducedPhase
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Contours.PhaseLift
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Contours.SegmentArgument
import SchubertSandwich.AlgebraicAlgorithms.Neff.Contours.ContourTriangle

/-! # Counting roots inside a triangle by three signed polynomial variations -/

namespace PolynomialSystems

open Complex Polynomial Finset Set
open scoped Polynomial BigOperators Classical

/-- Neff's variation for the two component polynomials along a segment. -/
noncomputable def neffSegmentVariation (q : ℂ[X]) (a b : ℂ) (t : ℝ) : ℕ :=
  let u := componentPolynomial (linePolynomial q a b) false
  let v := componentPolynomial (linePolynomial q a b) true
  sturmVariation u (neffSturmSecond u v) t

/-- The phase increments along a root-free segment measured in any continuous real parameter
agree with the sum of turns of the polynomial's linear factors. -/
theorem sturmVariation_arg_change_of_param {ι : Type*} [Fintype ι] {q : ℂ[X]}
    (roots : ι → ℂ) (lead : ℂ) (hlead : lead ≠ 0)
    (hfac : q = C lead * ∏ i, (X - C (roots i))) (a b : ℂ)
    (havoid : ∀ i, ContourAvoids a b (roots i)) (u v : ℝ[X])
    (z : ℝ → ℂ) (zCont : Continuous z) (parameter : ℝ → ℝ) (parameterCont : Continuous parameter)
    (hre : ∀ s, (z s).re = u.eval s) (him : ∀ s, (z s).im = v.eval s)
    (halong : ∀ t ∈ Set.Icc (0 : ℝ) 1, z (parameter t) = q.eval (contourPoint a b t)) :
    Real.pi * ((sturmVariation u (neffSturmSecond u v) (parameter 1) : ℝ) -
      sturmVariation u (neffSturmSecond u v) (parameter 0)) =
        (∑ i, ((b - roots i) / (a - roots i)).arg) -
          argModPi (q.eval b) + argModPi (q.eval a) := by
  let phase := fun t => sturmPhase u (neffSturmSecond u v) z (parameter t)
  have hz (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : z (parameter t) ≠ 0 := by
    rw [halong t ht]
    exact polynomial_eval_ne_zero_of_factors roots lead hfac hlead (fun i => havoid i t ht)
  have hphase : ContinuousOn phase (Set.Icc 0 1) := by
    intro t ht
    have h := continuousAt_sturmPhase_coordinates (x := parameter t)
      zCont.continuousAt (hz t ht) hre him
    exact (ContinuousAt.comp' h parameterCont.continuousAt).continuousWithinAt
  have hexp t (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      exp (2 * (phase t : ℂ) * I) = exp (2 * (segmentArgumentLift q roots a b t : ℂ) * I) := by
    rw [show phase t = sturmPhase u (neffSturmSecond u v) z (parameter t) from rfl,
      exp_two_mul_sturmPhase _ _ _ _ (hz t ht), halong t ht,
      exp_segmentArgumentLift roots lead hfac hlead a b havoid ht]
  have ht₀ : (0 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have ht₁ : (1 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have harg := phase_increment_eq (isPreconnected_Icc (α := ℝ) (a := 0) (b := 1))
    hphase (continuousOn_segmentArgumentLift q roots a b havoid) hexp ht₀ ht₁
  rw [segmentArgumentLift_zero _ _ _ _ havoid] at harg
  have heq (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      phase t = argModPi (q.eval (contourPoint a b t)) +
        Real.pi * sturmVariation u (neffSturmSecond u v) (parameter t) := by
    simp only [phase, sturmPhase, halong t ht]
  rw [heq 0 ht₀, heq 1 ht₁, contourPoint_zero, contourPoint_one,
    segmentArgumentLift, contourPoint_one] at harg
  linear_combination harg

private theorem neffSegmentVariation_arg_change {ι : Type*} [Fintype ι]
    {q : ℂ[X]} (roots : ι → ℂ) (lead : ℂ) (hlead : lead ≠ 0)
    (hfac : q = C lead * ∏ i, (X - C (roots i))) (a b : ℂ)
    (havoid : ∀ i, ContourAvoids a b (roots i)) :
    Real.pi * ((neffSegmentVariation q a b 1 : ℝ) - neffSegmentVariation q a b 0) =
      (∑ i, ((b - roots i) / (a - roots i)).arg) -
        argModPi (q.eval b) + argModPi (q.eval a) := by
  let u := componentPolynomial (linePolynomial q a b) false
  let v := componentPolynomial (linePolynomial q a b) true
  let z := fun t : ℝ => q.eval (contourPoint a b t)
  have hz : Continuous z := q.continuous.comp (continuous_contourPoint a b)
  have hr (t : ℝ) : (z t).re = u.eval t := by
    simp [z, u, componentPolynomial_eval]
  have hi (t : ℝ) : (z t).im = v.eval t := by
    simp [z, v, componentPolynomial_eval]
  exact sturmVariation_arg_change_of_param roots lead hlead hfac a b havoid
    u v z hz id continuous_id hr hi (fun _ _ => rfl)

private theorem ContourTriangle.argument_sum (T : ContourTriangle) (root : ℂ)
    (harea : 0 < orientedSide T.first T.second T.third) (havoid : T.Avoids root) :
    ((T.second - root) / (T.first - root)).arg +
      ((T.third - root) / (T.second - root)).arg +
      ((T.first - root) / (T.third - root)).arg =
        if T.Inside root then 2 * Real.pi else 0 := by
  classical
  have h := congrArg Complex.im (T.integral_inv_sub root harea havoid)
  rw [ContourTriangle.integral, contourSegmentIntegral_inv_sub havoid.1,
    contourSegmentIntegral_inv_sub havoid.2.1,
    contourSegmentIntegral_inv_sub havoid.2.2] at h
  by_cases ht : T.Inside root
  · simpa [ht, Complex.log_im, Complex.mul_im, Complex.mul_re] using h
  · simpa [ht, Complex.log_im] using h

/-- Twice the enclosed root count is the sum of the rises in the signed variation
on the three oriented segments. Repeated factors contribute their full multiplicities. -/
theorem ContourTriangle.twice_rootCount_eq_variations {ι : Type*} [Fintype ι]
    (T : ContourTriangle) (harea : 0 < orientedSide T.first T.second T.third)
    (q : ℂ[X]) (roots : ι → ℂ) (lead : ℂ) (hlead : lead ≠ 0)
    (hfac : q = C lead * ∏ i, (X - C (roots i))) (havoid : ∀ i, T.Avoids (roots i)) :
    (let Δ a b := (neffSegmentVariation q a b 1 : ℤ) - neffSegmentVariation q a b 0
     Δ T.first T.second + Δ T.second T.third + Δ T.third T.first) =
      2 * ((Finset.univ.filter fun i => T.Inside (roots i)).card : ℤ) := by
  classical
  let Δ := fun a b => (neffSegmentVariation q a b 1 : ℝ) - neffSegmentVariation q a b 0
  let A := fun a b : ℂ => ∑ i, ((b - roots i) / (a - roots i)).arg
  let S := Finset.univ.filter fun i => T.Inside (roots i)
  have h12 := neffSegmentVariation_arg_change roots lead hlead hfac T.first T.second
    (fun i => (havoid i).1)
  have h23 := neffSegmentVariation_arg_change roots lead hlead hfac T.second T.third
    (fun i => (havoid i).2.1)
  have h31 := neffSegmentVariation_arg_change roots lead hlead hfac T.third T.first
    (fun i => (havoid i).2.2)
  have htotal : A T.first T.second + A T.second T.third + A T.third T.first =
      (S.card : ℝ) * (2 * Real.pi) := by
    unfold A
    simp only [← Finset.sum_add_distrib]
    trans ∑ i : ι, if T.Inside (roots i) then 2 * Real.pi else 0
    · exact Finset.sum_congr rfl fun i _ => T.argument_sum (roots i) harea (havoid i)
    · simp [S, Finset.sum_ite, nsmul_eq_mul]
  have hR : Δ T.first T.second + Δ T.second T.third + Δ T.third T.first = 2 * S.card := by
    apply mul_left_cancel₀ Real.pi_ne_zero
    dsimp only [Δ]
    dsimp only [A] at htotal
    linear_combination h12 + h23 + h31 + htotal
  dsimp only [Δ, S] at hR
  exact_mod_cast hR

end PolynomialSystems
