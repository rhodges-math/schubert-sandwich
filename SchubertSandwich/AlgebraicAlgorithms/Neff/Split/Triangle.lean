
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Splitting.BalancedDiamond
import SchubertSandwich.AlgebraicAlgorithms.Neff.Contours.ContourTriangle

/-! # Finite contours for the two splitting cones -/

namespace PolynomialSystems

open Complex

/-- The two oblique directions of one cone have signed real coordinate one and
opposite imaginary coordinates. -/
noncomputable def neffSplitDirection (right upper : Bool) (slope : ℝ) : ℂ :=
  ⟨if right then 1 else -1, if upper then slope else -slope⟩

/-- Each split ray has horizontal direction of magnitude one. -/
@[simp] theorem neffSplitDirection_abs_re (right upper : Bool) (slope : ℝ) :
    |(neffSplitDirection right upper slope).re| = 1 := by
  cases right <;> simp [neffSplitDirection]

/-- Each split ray has vertical direction of magnitude equal to the nonnegative slope. -/
@[simp] theorem neffSplitDirection_abs_im (right upper : Bool) {slope : ℝ} (hs : 0 ≤ slope) :
    |(neffSplitDirection right upper slope).im| = slope := by
  cases upper <;> simp [neffSplitDirection, abs_of_nonneg hs]

/-- The boundary is traversed counterclockwise for either cone. -/
noncomputable def neffSplitTriangle (right : Bool) (center radius slope : ℝ) : ContourTriangle :=
  ⟨center, (center : ℂ) + (radius : ℂ) * neffSplitDirection right (!right) slope,
    (center : ℂ) + (radius : ℂ) * neffSplitDirection right right slope⟩

private theorem neffSplitTriangle_sides (right : Bool) (x R γ : ℝ) (r : ℂ) :
    let T := neffSplitTriangle right x R γ
    let coordinate := if right then r.re - x else x - r.re
    let ordinate := if right then r.im else -r.im
    orientedSide T.first T.second r = R * (γ * coordinate + ordinate) ∧
      orientedSide T.second T.third r = 2 * R * γ * (R - coordinate) ∧
      orientedSide T.third T.first r = R * (γ * coordinate - ordinate) := by
  cases right <;>
    simp [neffSplitTriangle, neffSplitDirection, orientedSide, Complex.mul_re, Complex.mul_im] <;>
    exact ⟨by ring, by ring, by ring⟩

/-- Positive extent and slope give positive counterclockwise area. -/
theorem neffSplitTriangle_area_pos (right : Bool) (x : ℝ) {R γ : ℝ} (hR : 0 < R) (hγ : 0 < γ) :
    let T := neffSplitTriangle right x R γ
    0 < orientedSide T.first T.second T.third := by
  have h : 0 < 2 * R * R * γ := by positivity
  cases right <;>
    simp [neffSplitTriangle, neffSplitDirection, orientedSide, Complex.mul_re, Complex.mul_im] <;>
    linarith only [h]

/-- Interior membership consists of the strict cone inequalities and the
upper bound on the signed horizontal coordinate. -/
theorem neffSplitTriangle_inside_iff (right : Bool) (x : ℝ) {R γ : ℝ} (hR : 0 < R)
    (hγ : 0 < γ) (r : ℂ) :
    (neffSplitTriangle right x R γ).Inside r ↔
      |r.im| < γ * (if right then r.re - x else x - r.re) ∧
        (if right then r.re - x else x - r.re) < R := by
  obtain ⟨h₀, h₁, h₂⟩ := neffSplitTriangle_sides right x R γ r
  unfold ContourTriangle.Inside
  rw [h₀, h₁, h₂, mul_pos_iff_of_pos_left hR, mul_pos_iff_of_pos_left (by positivity : 0 <
    2 * R * γ),
    mul_pos_iff_of_pos_left hR, sub_pos, abs_lt]
  cases right <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> constructor
  all_goals first
    | rintro ⟨h₁, h₂, h₃⟩
      exact ⟨⟨by linarith, by linarith⟩, h₂⟩
    | rintro ⟨⟨h₁, h₂⟩, h₃⟩
      exact ⟨by linarith, h₃, by linarith⟩

private theorem contourPoint_reverse (a b : ℂ) (t : ℝ) :
    contourPoint b a t = contourPoint a b (1 - t) := by
  simp only [contourPoint, Complex.ofReal_sub, Complex.ofReal_one]
  ring

/-- Every parameter point on the ray satisfies its absolute-coordinate equation. -/
theorem contourPoint_neffRay_abs_relation (right upper : Bool) (x : ℝ) {R γ t : ℝ}
    (hR : 0 ≤ R) (hγ : 0 ≤ γ) (ht : 0 ≤ t) :
    let z := contourPoint x ((x : ℂ) + (R : ℂ) * neffSplitDirection right upper γ) t
    |z.im| = γ * |z.re - x| := by
  cases right <;> cases upper <;>
    simp [contourPoint, neffSplitDirection, Complex.mul_re, Complex.mul_im, abs_mul,
      abs_of_nonneg hR, abs_of_nonneg hγ, abs_of_nonneg ht, abs_of_nonneg (mul_nonneg ht hR)] <;>
    ring

private theorem contourPoint_neffVertical_re (right : Bool) (x R γ t : ℝ) :
    let T := neffSplitTriangle right x R γ
    (contourPoint T.second T.third t).re = if right then x + R else x - R := by
  cases right <;>
    simp [neffSplitTriangle, contourPoint, neffSplitDirection, Complex.mul_re, Complex.mul_im,
      sub_eq_add_neg]

/-- If the two boundary ray slopes miss the root and the vertical side is
outside its radius bound, the root avoids all three closed segments. -/
theorem neffSplitTriangle_avoids (right : Bool) {x R γ cap : ℝ}
    (hx : |x| ≤ cap) (hR : 2 * cap < R) (hγ : 0 ≤ γ) {r : ℂ} (hr : |r.re| ≤ cap)
    (hRay : |r.im| ≠ γ * |r.re - x|) :
    (neffSplitTriangle right x R γ).Avoids r := by
  let T := neffSplitTriangle right x R γ
  have hR₀ : 0 ≤ R := by linarith [abs_nonneg x]
  change ContourAvoids T.first T.second r ∧ ContourAvoids T.second T.third r ∧
    ContourAvoids T.third T.first r
  refine ⟨?_, ?_, ?_⟩
  · intro t ht he
    have h := contourPoint_neffRay_abs_relation right (!right) x hR₀ hγ ht.1
    change |(contourPoint T.first T.second t).im| =
      γ * |(contourPoint T.first T.second t).re - x| at h
    exact hRay (he ▸ h)
  · intro t _ he
    have h := congrArg Complex.re he
    rw [contourPoint_neffVertical_re] at h
    have hbx := abs_le.mp hx
    have hbr := abs_le.mp hr
    cases right <;> simp at h <;> linarith
  · intro t ht he
    rw [contourPoint_reverse] at he
    have h := contourPoint_neffRay_abs_relation right right x hR₀ hγ (sub_nonneg.mpr ht.2)
    change |(contourPoint T.first T.third (1 - t)).im| =
      γ * |(contourPoint T.first T.third (1 - t)).re - x| at h
    exact hRay (he ▸ h)

/-- At a boundary-free slope the finite contour contains exactly the roots
in the closed cone, since the vertical edge lies outside the radius bound. -/
theorem neffSplitTriangle_inside_iff_cone (right : Bool) {x R γ cap : ℝ}
    (hx : |x| ≤ cap) (hR : 2 * cap < R) (hγ : 0 < γ) {r : ℂ} (hr : |r.re| ≤ cap)
    (hRay : |r.im| ≠ γ * |r.re - x|) :
    (neffSplitTriangle right x R γ).Inside r ↔ splittingCone right x γ r := by
  have hR' : 0 < R := by linarith [abs_nonneg x]
  rw [neffSplitTriangle_inside_iff right x hR' hγ]
  let d := if right then r.re - x else x - r.re
  have hcut : d < R := by
    dsimp [d]
    split <;> linarith [(abs_le.mp hx).1, (abs_le.mp hx).2, (abs_le.mp hr).1, (abs_le.mp hr).2]
  unfold splittingCone
  change (|r.im| < γ * d ∧ d < R) ↔ |r.im| ≤ γ * d
  refine ⟨fun h => h.1.le, fun h => ⟨?_, hcut⟩⟩
  have hd : 0 ≤ d := by
    by_contra! hn
    linarith [abs_nonneg r.im, mul_neg_of_pos_of_neg hγ hn]
  have hre : |r.re - x| = d := by
    cases right
    · change 0 ≤ x - r.re at hd
      change |r.re - x| = x - r.re
      rw [abs_sub_comm, abs_of_nonneg hd]
    · exact abs_of_nonneg hd
  rw [hre] at hRay
  exact lt_of_le_of_ne h hRay


/-- Inside the horizontal bound, equality with the ray equation places the
point on one of the four finite oblique segments. -/
theorem exists_splitRay_parameter_of_equality {x R γ : ℝ} (hR : 0 < R) {z : ℂ}
    (hcoord : |z.re - x| ≤ R) (hEq : |z.im| = γ * |z.re - x|) :
    ∃ right upper : Bool, ∃ t ∈ Set.Icc (0 : ℝ) 1,
      contourPoint (x : ℂ) ((x : ℂ) + (R : ℂ) * neffSplitDirection right upper γ) t = z := by
  let t := |z.re - x| / R
  let right := decide (x ≤ z.re)
  let upper := decide (0 ≤ z.im)
  have hmul : t * R = |z.re - x| := div_mul_cancel₀ _ hR.ne'
  refine ⟨right, upper, t, ⟨div_nonneg (abs_nonneg _) hR.le, (div_le_one hR).mpr hcoord⟩, ?_⟩
  apply Complex.ext
  · by_cases h : x ≤ z.re
    · have hd := abs_of_nonneg (sub_nonneg.mpr h)
      simp [contourPoint, neffSplitDirection, right, h, Complex.mul_re, Complex.mul_im]
      linarith
    · have hd := abs_of_neg (sub_neg.mpr (lt_of_not_ge h))
      simp [contourPoint, neffSplitDirection, right, h, Complex.mul_re, Complex.mul_im]
      linarith
  · by_cases h : 0 ≤ z.im
    · have hd : z.im = γ * (t * R) := by rw [hmul, ← hEq, abs_of_nonneg h]
      simp [contourPoint, neffSplitDirection, upper, h, Complex.mul_re, Complex.mul_im]
      linarith [show t * (R * γ) = γ * (t * R) by ring]
    · have hd : z.im = -(γ * (t * R)) := by rw [hmul, ← hEq, abs_of_neg (lt_of_not_ge h), neg_neg]
      simp [contourPoint, neffSplitDirection, upper, h, Complex.mul_re, Complex.mul_im]
      linarith [show t * (R * -γ) = -(γ * (t * R)) by ring]

end PolynomialSystems
