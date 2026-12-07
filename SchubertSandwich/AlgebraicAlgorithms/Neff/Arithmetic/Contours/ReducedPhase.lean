
import SchubertSandwich.AlgebraicAlgorithms.Neff.Roots.SturmPhase
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Roots.CommonFactors

/-! # Sturm variation for the two coordinates of a complex path -/

namespace PolynomialSystems

open Complex Filter Polynomial
open scoped Polynomial Topology

/-- Neff initializes the chain with a term of no larger degree than its first term. -/
noncomputable def neffSturmSecond (u v : ℝ[X]) : ℝ[X] :=
  if u.degree < v.degree then v % u else v

private theorem neffSturmSecond_eval_of_first_zero {u v : ℝ[X]} {x : ℝ} (h : u.eval x = 0) :
    (neffSturmSecond u v).eval x = v.eval x := by
  unfold neffSturmSecond
  split_ifs
  · have heval := congrArg (Polynomial.eval x) (EuclideanDomain.mod_add_div v u)
    simpa [h] using heval
  · rfl

private theorem evaluationSign_pos_mul {r : ℝ} (hr : 0 < r) (v : ℝ) :
    evaluationSign (r * v) = evaluationSign v := by
  by_cases hv : v = 0
  · simp [hv]
  · simp [evaluationSign, mul_ne_zero hr.ne' hv, hv, hr]

private theorem variation_mul_nonzero_factor {d p q : ℝ[X]} {x : ℝ}
    (hd : d.eval x ≠ 0) :
    sturmVariation (d * p) (d * q) x = sturmVariation p q x := by
  have hd0 : d ≠ 0 := by rintro rfl; exact hd eval_zero
  simp only [sturmVariation, sturmSignList, sturmSeq_mul_left hd0, List.map_map,
    Function.comp_def, eval_mul]
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · rw [← signVariation_map_not ((sturmSeq p q).map fun f => evaluationSign (f.eval x))]
    simp only [List.map_map, Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro f _
    rw [show d.eval x * f.eval x = -((-d.eval x) * f.eval x) by ring,
      evaluationSign_negate, evaluationSign_pos_mul (neg_pos.mpr hneg)]
  · congr 1
    apply List.map_congr_left
    intro f _
    exact evaluationSign_pos_mul hpos _

private theorem argModPi_eq_pi_div_two {z : ℂ} (hz : z ≠ 0) (hre : z.re = 0) :
    argModPi z = Real.pi / 2 := by
  have him : z.im ≠ 0 := fun h => hz (Complex.ext hre h)
  rcases lt_or_gt_of_ne him with hn | hp
  · rw [argModPi, rightPhaseRepresentative, ite_eq_right]
    · exact arg_eq_pi_div_two_iff.mpr ⟨by simp [hre], by simpa using neg_pos.mpr hn⟩
    · simp [hre, hn.not_ge]
  · rw [argModPi, rightPhaseRepresentative, ite_eq_left]
    · exact arg_eq_pi_div_two_iff.mpr ⟨hre, hp⟩
    · simp [hre, hp.le]

/-- The phase correction for a root-free portion of a complex polynomial path
is continuous even when a component vanishes or the components have common
zeros elsewhere. -/
theorem continuousAt_sturmPhase_coordinates {u v : ℝ[X]} {z : ℝ → ℂ} {x : ℝ}
    (hcont : ContinuousAt z x) (hz : z x ≠ 0)
    (hre : ∀ t, (z t).re = u.eval t) (him : ∀ t, (z t).im = v.eval t) :
    ContinuousAt (sturmPhase u (neffSturmSecond u v) z) x := by
  by_cases hu : u = 0
  · have hregular : ∀ᶠ y in 𝓝 x, z y ≠ 0 := by
      have hn : z x ∈ ({0} : Set ℂ)ᶜ := by simpa using hz
      have hh : ∀ᶠ y in 𝓝 x, z y ∈ ({0} : Set ℂ)ᶜ :=
        hcont (isOpen_compl_singleton.mem_nhds hn)
      simpa using hh
    apply (continuousAt_const (y := Real.pi / 2)).congr_of_eventuallyEq
    filter_upwards [hregular] with y hy
    have hr : (z y).re = 0 := by simp [hre, hu]
    simp only [sturmPhase, sturmVariation, sturmSignList, hu, sturmSeq_zero_left, List.map_nil]
    have hnil : signVariation [] = 0 := by
      simpa only [signVariation, List.filterMap, id] using signVariation_singleton none
    rw [argModPi_eq_pi_div_two hy hr, hnil, Nat.cast_zero, mul_zero, add_zero]
  let r := neffSturmSecond u v
  let d := EuclideanDomain.gcd u r
  let p := u / d
  let q := r / d
  have hd0 : d ≠ 0 := by
    intro hd
    exact hu (zero_dvd_iff.mp (hd ▸ EuclideanDomain.gcd_dvd_left u r))
  have hup : d * p = u := EuclideanDomain.mul_div_cancel' hd0 (EuclideanDomain.gcd_dvd_left _ _)
  have hvr : d * q = r := EuclideanDomain.mul_div_cancel' hd0 (EuclideanDomain.gcd_dvd_right _ _)
  have hp : p ≠ 0 := by
    intro hz
    exact hu (hup.symm.trans (by rw [hz, mul_zero]))
  have hrex (t : ℝ) : (z t).re = d.eval t * p.eval t := by rw [hre, ← eval_mul, hup]
  have himx (hpx : p.eval x = 0) : (z x).im = d.eval x * q.eval x := by
    have hu0 : u.eval x = 0 := by rw [← hup, eval_mul, hpx, mul_zero]
    rw [him, ← eval_mul, hvr]
    exact (neffSturmSecond_eval_of_first_zero hu0).symm
  have hdx : d.eval x ≠ 0 := by
    intro hzero
    have hux : u.eval x = 0 := by rw [← hup, eval_mul, hzero, zero_mul]
    have hvx : v.eval x = 0 := by
      rw [← neffSturmSecond_eval_of_first_zero hux, ← show d * q = neffSturmSecond u v from hvr]
      rw [eval_mul, hzero, zero_mul]
    exact hz (Complex.ext (hre x |>.trans hux) (him x |>.trans hvx))
  have hc : IsCoprime p q := coprime_div_euclidean_gcd hd0
  apply (continuousAt_sturmPhase hc hp hcont hdx hrex himx).congr_of_eventuallyEq
  filter_upwards [eventually_polynomial_sign hdx] with y hy
  have hdy : d.eval y ≠ 0 := by
    intro hzero
    exact hdx ((evaluationSign_eq_none_iff _).mp
      (hy.symm.trans ((evaluationSign_eq_none_iff _).mpr hzero)))
  have hv : sturmVariation u r y = sturmVariation p q y := by
    rw [← hup, ← hvr]
    exact variation_mul_nonzero_factor hdy
  change sturmPhase u r z y = sturmPhase p q z y
  simp only [sturmPhase, hv]

/-- Sturm's phase correction changes the angle by an integer multiple of π. -/
theorem exp_two_mul_sturmPhase (p q : ℝ[X]) (z : ℝ → ℂ) (x : ℝ) (hz : z x ≠ 0) :
    exp (2 * (sturmPhase p q z x : ℂ) * I) = (z x / (‖z x‖ : ℂ)) ^ 2 := by
  simp only [sturmPhase, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast]
  have hsum : 2 * ((argModPi (z x) : ℂ) + (Real.pi : ℂ) * ↑(sturmVariation p q x)) * I =
      2 * (argModPi (z x) : ℂ) * I + (sturmVariation p q x : ℂ) * (2 * Real.pi * I) := by ring
  rw [hsum, exp_add, exp_two_mul_argModPi _ hz]
  rw [← Int.cast_natCast (R := ℂ) (sturmVariation p q x), exp_int_mul_two_pi_mul_I, mul_one]

end PolynomialSystems
