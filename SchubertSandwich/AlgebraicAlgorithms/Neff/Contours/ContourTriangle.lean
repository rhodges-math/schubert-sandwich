import SchubertSandwich.AlgebraicAlgorithms.Neff.Contours.ContourSegments

/-! # The simple-pole integral on a triangle -/

namespace PolynomialSystems

open Complex
open scoped Classical

noncomputable section

/-- The signed twice-area of the ordered points `a,b,root`. -/
def orientedSide (a b root : ℂ) : ℝ :=
  (a.re - root.re) * (b.im - root.im) - (a.im - root.im) * (b.re - root.re)

/-- Three vertices traversed in order and then back to the first vertex. -/
structure ContourTriangle where
  /-- The first vertex of the oriented triangle. -/
  first : ℂ
  /-- The second vertex of the oriented triangle. -/
  second : ℂ
  /-- The third vertex of the oriented triangle. -/
  third : ℂ

/-- The integral along the three directed sides. -/
def ContourTriangle.integral (T : ContourTriangle) (f : ℂ → ℂ) : ℂ :=
  contourSegmentIntegral T.first T.second f + contourSegmentIntegral T.second T.third f +
    contourSegmentIntegral T.third T.first f

/-- The point avoids all three closed sides. -/
def ContourTriangle.Avoids (T : ContourTriangle) (r : ℂ) : Prop :=
  ContourAvoids T.first T.second r ∧ ContourAvoids T.second T.third r ∧
    ContourAvoids T.third T.first r

/-- The positive-side description of the interior of a counterclockwise triangle. -/
def ContourTriangle.Inside (T : ContourTriangle) (r : ℂ) : Prop :=
  0 < orientedSide T.first T.second r ∧ 0 < orientedSide T.second T.third r ∧
    0 < orientedSide T.third T.first r

/-- The sum of the three oriented side tests is the oriented area determinant of the triangle. -/
theorem ContourTriangle.sideSum (T : ContourTriangle) (r : ℂ) :
    orientedSide T.first T.second r + orientedSide T.second T.third r +
      orientedSide T.third T.first r = orientedSide T.first T.second T.third := by
  unfold orientedSide
  ring

private theorem endpointRatio_im (a b r : ℂ) :
    (((b - r) / (a - r)).im) = orientedSide a b r / Complex.normSq (a - r) := by
  rw [Complex.div_im, ← sub_div]
  simp only [orientedSide, Complex.sub_re, Complex.sub_im]
  ring

private theorem arg_pos_iff_of_slitPlane {q : ℂ} (hq : q ∈ Complex.slitPlane) :
    0 < q.arg ↔ 0 < q.im := by
  have hzero : q.arg = 0 ↔ q.im = 0 := by
    constructor
    · exact fun h => (Complex.arg_eq_zero_iff.mp h).2
    · intro h
      have hre := (Complex.mem_slitPlane_iff.mp hq).resolve_right (not_not.mpr h)
      exact Complex.arg_eq_zero_iff.mpr ⟨hre.le, h⟩
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, Complex.arg_nonneg_iff]
  exact and_congr_right fun _ => not_congr (eq_comm.trans (hzero.trans eq_comm))

private theorem arg_ratio_pos_iff {a b r : ℂ} (h : ContourAvoids a b r) :
    0 < ((b - r) / (a - r)).arg ↔ 0 < orientedSide a b r := by
  have hn : 0 < Complex.normSq (a - r) := Complex.normSq_pos.mpr (sub_ne_zero.mpr h.left_ne)
  rw [arg_pos_iff_of_slitPlane (endpointRatio_mem_slitPlane h), endpointRatio_im,
    lt_div_iff₀ hn, zero_mul]

private theorem arg_slitPlane_lt_pi {q : ℂ} (hq : q ∈ Complex.slitPlane) :
    q.arg < Real.pi :=
  Complex.arg_lt_pi_iff.mpr ((Complex.mem_slitPlane_iff.mp hq).imp le_of_lt id)

/-- The normalized simple-pole integral is one in the interior, and zero outside. -/
theorem ContourTriangle.integral_inv_sub (T : ContourTriangle) (r : ℂ)
    (harea : 0 < orientedSide T.first T.second T.third) (h : T.Avoids r) :
    T.integral (fun z => (z - r)⁻¹) =
      if T.Inside r then (2 : ℂ) * Real.pi * Complex.I else 0 := by
  classical
  unfold ContourTriangle.integral
  rw [contourSegmentIntegral_inv_sub h.1, contourSegmentIntegral_inv_sub h.2.1,
    contourSegmentIntegral_inv_sub h.2.2]
  let a := T.first - r
  let b := T.second - r
  let c := T.third - r
  let u := b / a
  let v := c / b
  let w := a / c
  let S := u.arg + v.arg + w.arg
  change Complex.log u + Complex.log v + Complex.log w = _
  have hu : u ∈ Complex.slitPlane := endpointRatio_mem_slitPlane h.1
  have hv : v ∈ Complex.slitPlane := endpointRatio_mem_slitPlane h.2.1
  have hw : w ∈ Complex.slitPlane := endpointRatio_mem_slitPlane h.2.2
  have hExp : Complex.exp (Complex.log u + Complex.log v + Complex.log w) = 1 := by
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero hu),
      Complex.exp_log (Complex.slitPlane_ne_zero hv),
      Complex.exp_log (Complex.slitPlane_ne_zero hw)]
    change b / a * (c / b) * (a / c) = 1
    have ha : a ≠ 0 := sub_ne_zero.mpr h.1.left_ne
    have hb : b ≠ 0 := sub_ne_zero.mpr h.1.right_ne
    have hc : c ≠ 0 := sub_ne_zero.mpr h.2.1.right_ne
    field_simp [ha, hb, hc]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hExp
  have him : S = (k : ℝ) * (2 * Real.pi) := by
    simpa [S, Complex.log_im, Complex.mul_im] using congrArg Complex.im hk
  have hπ : 0 < 2 * Real.pi := by positivity
  have hupos : 0 < u.arg ↔ 0 < orientedSide T.first T.second r := arg_ratio_pos_iff h.1
  have hvpos : 0 < v.arg ↔ 0 < orientedSide T.second T.third r := arg_ratio_pos_iff h.2.1
  have hwpos : 0 < w.arg ↔ 0 < orientedSide T.third T.first r := arg_ratio_pos_iff h.2.2
  by_cases hin : T.Inside r
  · rw [ite_eq_left hin, hk]
    have hS0 : 0 < S := by
      unfold S
      linarith [hupos.mpr hin.1, hvpos.mpr hin.2.1, hwpos.mpr hin.2.2]
    have hS2 : S < 2 * (2 * Real.pi) := by
      unfold S
      linarith [arg_slitPlane_lt_pi hu, arg_slitPlane_lt_pi hv, arg_slitPlane_lt_pi hw,
        Real.pi_pos]
    have hk0 : 0 < (k : ℝ) := (mul_pos_iff_of_pos_right hπ).mp (him ▸ hS0)
    have hk2 : (k : ℝ) < 2 := by
      by_contra h'
      have hm := mul_le_mul_of_nonneg_right (not_lt.mp h') hπ.le
      rw [← him] at hm
      exact (not_lt_of_ge hm) hS2
    have hk0' : (0 : ℤ) < k := by exact_mod_cast hk0
    have hk2' : k < (2 : ℤ) := by exact_mod_cast hk2
    have hk1 : k = 1 := by omega
    simp [hk1]
  · rw [ite_eq_right hin, hk]
    have hnonpos : u.arg ≤ 0 ∨ v.arg ≤ 0 ∨ w.arg ≤ 0 := by
      by_contra h'
      push Not at h'
      exact hin ⟨hupos.mp h'.1, hvpos.mp h'.2.1, hwpos.mp h'.2.2⟩
    have hpos : 0 < u.arg ∨ 0 < v.arg ∨ 0 < w.arg := by
      by_contra h'
      push Not at h'
      have hu' : orientedSide T.first T.second r ≤ 0 := not_lt.mp (hupos.mpr.mt (not_lt.mpr h'.1))
      have hv' : orientedSide T.second T.third r ≤ 0 := not_lt.mp (hvpos.mpr.mt (not_lt.mpr h'.2.1))
      have hw' : orientedSide T.third T.first r ≤ 0 := not_lt.mp (hwpos.mpr.mt (not_lt.mpr h'.2.2))
      linarith [T.sideSum r]
    have hSupper : S < 2 * Real.pi := by
      unfold S
      rcases hnonpos with hx | hx | hx <;>
        linarith [arg_slitPlane_lt_pi hu, arg_slitPlane_lt_pi hv, arg_slitPlane_lt_pi hw]
    have hSlower : -1 * (2 * Real.pi) < S := by
      unfold S
      rcases hpos with hx | hx | hx <;>
        linarith [Complex.neg_pi_lt_arg u, Complex.neg_pi_lt_arg v, Complex.neg_pi_lt_arg w]
    have hku : (k : ℝ) < 1 := by
      by_contra h'
      have hm := mul_le_mul_of_nonneg_right (not_lt.mp h') hπ.le
      rw [← him, one_mul] at hm
      exact (not_lt_of_ge hm) hSupper
    have hkl : -1 < (k : ℝ) := by
      by_contra h'
      have hm := mul_le_mul_of_nonneg_right (not_lt.mp h') hπ.le
      rw [← him] at hm
      exact (not_lt_of_ge hm) hSlower
    have hku' : k < (1 : ℤ) := by exact_mod_cast hku
    have hkl' : (-1 : ℤ) < k := by exact_mod_cast hkl
    have hk0 : k = 0 := by omega
    simp [hk0]

end

end PolynomialSystems
