
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Contours.ArgumentModPi
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.Variation

/-! # A continuous correction of the phase by Sturm variation -/

namespace PolynomialSystems

open Complex Filter Polynomial
open scoped Polynomial Topology

private theorem continuousAt_argModPi_of_re_ne {z : ℂ} (hz : z.re ≠ 0) :
    ContinuousAt argModPi z := by
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · have hslit : -z ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl (by simpa using neg_pos.mpr hneg))
    have hc : ContinuousAt (fun w : ℂ => (-w).arg) z :=
      (continuousAt_arg hslit).comp continuous_neg.continuousAt
    apply hc.congr_of_eventuallyEq
    filter_upwards [continuous_re.continuousAt.eventually_lt continuousAt_const hneg] with w hw
    simp [argModPi, rightPhaseRepresentative, hw.not_gt, hw.ne]
  · have hc := continuousAt_arg (mem_slitPlane_iff.mpr (Or.inl hpos))
    apply hc.congr_of_eventuallyEq
    filter_upwards [continuousAt_const.eventually_lt continuous_re.continuousAt hpos] with w hw
    simp [argModPi, rightPhaseRepresentative, hw]

private theorem sturmVariation_head_of_second_ne {p q : ℝ[X]} {t : ℝ}
    (hp : p ≠ 0) (hq : q.eval t ≠ 0) :
    sturmVariation p q t = sturmVariation q ((-p) % q) t +
      (if p.eval t * q.eval t < 0 then 1 else 0) := by
  have hq0 : q ≠ 0 := by rintro rfl; exact hq eval_zero
  simp only [sturmVariation, sturmSignList, sturmSeq_cons hp, sturmSeq_cons hq0, List.map_cons]
  by_cases he : p.eval t = 0
  · simp [he, evaluationSign, signVariation]
  · simp only [evaluationSign, he, hq, ite_false]
    rw [signVariation_cons_pair]
    rcases lt_or_gt_of_ne he with hpn | hpp <;> rcases lt_or_gt_of_ne hq with hqn | hqp
    · simp [hpn.not_gt, hqn.not_gt, (mul_pos_of_neg_of_neg hpn hqn).not_gt]
    · simp [hpn.not_gt, hqp, mul_neg_of_neg_of_pos hpn hqp, add_comm]
    · simp [hpp, hqn.not_gt, mul_neg_of_pos_of_neg hpp hqn, add_comm]
    · simp [hpp, hqp, (mul_pos hpp hqp).not_gt]

private theorem eventually_lt_zero_iff_of_equal {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (h : f x = g x) (hn : f x ≠ 0) :
    ∀ᶠ y in 𝓝 x, (f y < 0 ↔ g y < 0) ∧ (0 < f y ↔ 0 < g y) := by
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · filter_upwards [hf.eventually_lt continuousAt_const hneg,
      hg.eventually_lt continuousAt_const (h ▸ hneg)] with y hy hy'
    exact ⟨iff_of_true hy hy', iff_of_false hy.not_gt hy'.not_gt⟩
  · filter_upwards [continuousAt_const.eventually_lt hf hpos,
      continuousAt_const.eventually_lt hg (h ▸ hpos)] with y hy hy'
    exact ⟨iff_of_false hy.not_gt hy'.not_gt, iff_of_true hy hy'⟩

/-- Add a multiple of π to the representative angle using the negative remainder sequence. -/
noncomputable def sturmPhase (p q : ℝ[X]) (z : ℝ → ℂ) (t : ℝ) : ℝ :=
  argModPi (z t) + Real.pi * sturmVariation p q t

/-- The adjusted phase is continuous at regular points, including crossings of the
imaginary axis. Both coordinates may have a common nonzero factor, and the
second polynomial need agree with the imaginary coordinate only on the axis. -/
theorem continuousAt_sturmPhase {p q scale : ℝ[X]} {z : ℝ → ℂ} {x : ℝ}
    (hc : IsCoprime p q) (hp : p ≠ 0) (hz : ContinuousAt z x)
    (hscale : scale.eval x ≠ 0) (hre : ∀ t, (z t).re = scale.eval t * p.eval t)
    (him : p.eval x = 0 → (z x).im = scale.eval x * q.eval x) :
    ContinuousAt (sturmPhase p q z) x := by
  by_cases hpx : p.eval x = 0
  · have hqx := (coprime_eval_disjoint hc x).resolve_left (fun h => h hpx)
    have himx : (z x).im ≠ 0 := by rw [him hpx]; exact mul_ne_zero hscale hqx
    have hstable := eventually_sturmVariation_stable (isCoprime_sturm_step hc) hqx
    have himContinuous : ContinuousAt (fun t => (z t).im) x := continuous_im.continuousAt.comp hz
    have hsign := eventually_lt_zero_iff_of_equal himContinuous
      (scale.continuousAt.mul q.continuousAt) (him hpx) himx
    have hsn : ∀ᶠ y in 𝓝 x, scale.eval y ≠ 0 := by
      filter_upwards [eventually_polynomial_sign hscale] with y hy
      intro hs
      exact hscale ((evaluationSign_eq_none_iff _).mp (hy.symm.trans
        ((evaluationSign_eq_none_iff _).mpr hs)))
    have hqn : ∀ᶠ y in 𝓝 x, q.eval y ≠ 0 := by
      filter_upwards [eventually_polynomial_sign hqx] with y hy
      intro hs
      exact hqx ((evaluationSign_eq_none_iff _).mp (hy.symm.trans
        ((evaluationSign_eq_none_iff _).mpr hs)))
    let upper := fun t => if 0 < (z t).im then z t else -z t
    have hupper : ContinuousAt (fun t => (upper t).arg) x := by
      rcases lt_or_gt_of_ne himx with hneg | hpos
      · have hslit : -z x ∈ slitPlane := mem_slitPlane_iff.mpr
          (Or.inr (by simp [hneg.ne]))
        have hnegZ : ContinuousAt (fun t : ℝ => -z t) x := hz.neg
        have harg : ContinuousAt (fun t => (-z t).arg) x :=
          ContinuousAt.comp' (f := fun t : ℝ => -z t) (continuousAt_arg hslit) hnegZ
        apply harg.congr_of_eventuallyEq
        filter_upwards [himContinuous.eventually_lt continuousAt_const hneg] with y hy
        simp [upper, hy.not_gt]
      · have hslit : z x ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr hpos.ne')
        have harg : ContinuousAt (fun t => (z t).arg) x := (continuousAt_arg hslit).comp hz
        apply harg.congr_of_eventuallyEq
        filter_upwards [continuousAt_const.eventually_lt himContinuous hpos] with y hy
        simp [upper, hy]
    apply (hupper.add (continuousAt_const (y := Real.pi * ↑(sturmVariation q ((-p) % q)
      x)))).congr_of_eventuallyEq
    filter_upwards [hstable, hsign, hsn, hqn] with y hv hsign' hsy hqy
    change ((z y).im < 0 ↔ scale.eval y * q.eval y < 0) ∧
      (0 < (z y).im ↔ 0 < scale.eval y * q.eval y) at hsign'
    have himy : (z y).im ≠ 0 := by
      rcases lt_or_gt_of_ne (mul_ne_zero hsy hqy) with hn | hn
      · exact (hsign'.1.mpr hn).ne
      · exact (hsign'.2.mpr hn).ne'
    have hprod : ((z y).re * (z y).im < 0) ↔ p.eval y * q.eval y < 0 := by
      calc
        _ ↔ (z y).re * (scale.eval y * q.eval y) < 0 := by rw [mul_neg_iff, mul_neg_iff,
          hsign'.1, hsign'.2]
        _ ↔ _ := by
          rw [hre y, show (scale.eval y * p.eval y) * (scale.eval y * q.eval y) =
            scale.eval y ^ 2 * (p.eval y * q.eval y) by ring]
          have hsq := sq_pos_of_ne_zero hsy
          simp [mul_neg_iff, hsq, hsq.not_gt]
    have hangle := argModPi_add_opposite_quadrant (z y) himy
    simp only [← mul_neg_iff, hprod] at hangle
    change _ = (upper y).arg at hangle
    change sturmPhase p q z y = (upper y).arg + _
    rw [sturmPhase, sturmVariation_head_of_second_ne hp hqy, Nat.cast_add, hv, ← hangle]
    split_ifs <;> push_cast <;> ring
  · have hrez : (z x).re ≠ 0 := by rw [hre]; exact mul_ne_zero hscale hpx
    have hcArg : ContinuousAt (fun t => argModPi (z t)) x :=
      (continuousAt_argModPi_of_re_ne hrez).comp hz
    have hvar : ContinuousAt (fun t => (sturmVariation p q t : ℝ)) x := by
      apply (continuousAt_const (y := (sturmVariation p q x : ℝ))).congr_of_eventuallyEq
      exact (eventually_sturmVariation_stable hc hpx).mono fun y h => by simp [h]
    exact hcArg.add (continuousAt_const.mul hvar)

end PolynomialSystems
