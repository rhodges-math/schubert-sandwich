
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! # The contribution of a single root to a horizontal change of argument -/

namespace PolynomialSystems

open Complex

private theorem arg_eq_arctan_of_positive_re {z : ℂ} (hz : 0 < z.re) :
    z.arg = Real.arctan (z.im / z.re) := by
  have h := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  rw [← tan_arg, Real.arctan_tan h.1 h.2]

private theorem arg_div_eq_sub_of_positive_im {a b : ℂ} (ha : 0 < a.im) (hb : 0 < b.im) :
    (b / a).arg = b.arg - a.arg := by
  have ha0 : a ≠ 0 := by intro he; simp [he] at ha
  have hb0 : b ≠ 0 := by intro he; simp [he] at hb
  have haπ : a.arg < Real.pi := arg_lt_pi_iff.mpr (Or.inr ha.ne')
  have hbπ : b.arg < Real.pi := arg_lt_pi_iff.mpr (Or.inr hb.ne')
  have hap : 0 ≤ a.arg := arg_nonneg_iff.mpr ha.le
  have hbp : 0 ≤ b.arg := arg_nonneg_iff.mpr hb.le
  have hrange : b.arg - a.arg ∈ Set.Ioc (-Real.pi) Real.pi := ⟨by linarith, by linarith⟩
  have h := arg_div_coe_angle hb0 ha0
  rw [← Real.Angle.coe_sub] at h
  exact (arg_coe_angle_eq_iff_eq_toReal.mp h).trans
    (Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr hrange)

/-- A lower-half-plane root whose rays to the two endpoints have slope at most
`slope` contributes a clockwise turn of at least `π - 2 arctan slope`. -/
theorem horizontalArgument_drop_of_triangle {r : ℂ} {a b slope : ℝ}
    (hs : 0 < slope) (him : r.im < 0)
    (hl : -r.im ≤ slope * (r.re - a)) (hr : -r.im ≤ slope * (b - r.re)) :
    (((b : ℂ) - r) / ((a : ℂ) - r)).arg ≤ -(Real.pi - 2 * Real.arctan slope) := by
  let left := (a : ℂ) - r
  let right := (b : ℂ) - r
  have hlpos : 0 < r.re - a := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos hs.le h]
  have hrpos : 0 < b - r.re := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos hs.le h]
  have hli : 0 < left.im := by simp [left, him]
  have hri : 0 < right.im := by simp [right, him]
  have hL : 0 < (-left).re := by simpa [left, neg_sub] using hlpos
  have hR : 0 < right.re := by simpa [right] using hrpos
  have htleft : (-left).arg = -Real.arctan ((-r.im) / (r.re - a)) := by
    rw [arg_eq_arctan_of_positive_re hL]
    simp [left, neg_sub, neg_div, Real.arctan_neg]
  have htright : right.arg = Real.arctan ((-r.im) / (b - r.re)) := by
    rw [arg_eq_arctan_of_positive_re hR]
    simp [right]
  have hturn : left.arg = Real.pi - Real.arctan ((-r.im) / (r.re - a)) := by
    rw [arg_neg_eq_arg_sub_pi_of_im_pos hli] at htleft
    linarith
  change (right / left).arg ≤ _
  rw [arg_div_eq_sub_of_positive_im hli hri, htright, hturn]
  have htanL := Real.arctan_mono ((div_le_iff₀ hlpos).mpr hl)
  have htanR := Real.arctan_mono ((div_le_iff₀ hrpos).mpr hr)
  linarith

/-- Other roots below the line cannot add a counterclockwise turn. -/
theorem horizontalArgument_le_zero_of_below {r : ℂ} {a b : ℝ}
    (hab : a ≤ b) (him : r.im < 0) :
    (((b : ℂ) - r) / ((a : ℂ) - r)).arg ≤ 0 := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · simp
  · apply le_of_lt
    rw [arg_neg_iff, Complex.div_im, ← sub_div]
    have hn : (a : ℂ) - r ≠ 0 := by
      intro he
      have h := congrArg Complex.im he
      simp [him.ne] at h
    apply div_neg_of_neg_of_pos _ (Complex.normSq_pos.mpr hn)
    simp only [Complex.sub_im, Complex.sub_re, Complex.ofReal_im, Complex.ofReal_re, zero_sub]
    have heq : (-r.im) * (a - r.re) - (b - r.re) * (-r.im) = (b - a) * r.im := by ring
    rw [heq]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr hab') him

end PolynomialSystems
