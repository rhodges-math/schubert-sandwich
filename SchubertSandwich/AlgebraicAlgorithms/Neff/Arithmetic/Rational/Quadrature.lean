
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction.Integral
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Rational.TaylorPanel

/-! # Rational quadrature on the finite splitting contours -/

namespace PolynomialSystems

open Complex Polynomial Finset
open scoped Polynomial BigOperators

/-- The exact rational geometric radius. -/
def rationalGeometricRadius (denominator precision step : ℕ) : ℚ :=
  (1 / 2 : ℚ) ^ precision * (1 + 1 / (denominator : ℚ)) ^ step

/-- The rational split uses the same geometric radius after casting to the reals. -/
theorem rationalGeometricRadius_cast (denominator precision step : ℕ) :
    (rationalGeometricRadius denominator precision step : ℝ) =
      neffGeometricRadius denominator precision step := by
  unfold rationalGeometricRadius neffGeometricRadius
  push_cast
  rfl

/-- Read the normalized radius on a slanted contour side. -/
def rationalRayParameter (denominator precision samples index : ℕ) : ℚ :=
  if index = 0 then 0 else rationalGeometricRadius denominator precision (index - 1) /
    rationalGeometricRadius denominator precision samples

/-- The rational ray sampling parameter agrees with its real counterpart. -/
theorem rationalRayParameter_cast (denominator precision samples index : ℕ) :
    (rationalRayParameter denominator precision samples index : ℝ) =
      neffRayParameter denominator precision samples index := by
  unfold rationalRayParameter neffRayParameter
  split_ifs <;> simp [rationalGeometricRadius_cast]

/-- Read the index as a parameter on the vertical contour side. -/
def rationalUniformParameter (count i : ℕ) : ℚ := (i : ℚ) / count

/-- The rational uniform grid gives the same edge parameters after casting to the reals. -/
theorem rationalUniformParameter_cast (count i : ℕ) :
    (rationalUniformParameter count i : ℝ) = uniformContourParameter count i := by
  unfold rationalUniformParameter uniformContourParameter
  push_cast
  rfl

/-- Interpolate exactly between the two rational panel endpoints. -/
def rationalPanelPoint (a b : GaussianRational) (t : ℚ) : GaussianRational :=
  a + (⟨t, 0⟩ : GaussianRational) * (b - a)

/-- Embedding a rational affine panel point gives the corresponding point of the complex segment. -/
theorem rationalPanelPoint_cast (a b : GaussianRational) (t : ℚ) :
    GaussianRational.toComplex (rationalPanelPoint a b t) =
      contourPoint (GaussianRational.toComplex a) (GaussianRational.toComplex b) t := by
  simp only [rationalPanelPoint, contourPoint, map_add, map_mul, map_sub]
  have he : GaussianRational.toComplex (⟨t, 0⟩ : GaussianRational) = (↑(t : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  rw [he]

/-- Rational endpoints of the oriented triangle, in the same cyclic order. -/
def rationalSplitVertex (right upper : Bool) (x radius slope : ℚ) : GaussianRational :=
  ⟨if right then x + radius else x - radius, if upper then radius * slope else -(radius * slope)⟩

/-- The rational split vertex embeds as the real center plus the scaled complex ray direction. -/
theorem rationalSplitVertex_cast (right upper : Bool) (x radius slope : ℚ) :
    GaussianRational.toComplex (rationalSplitVertex right upper x radius slope) =
      (↑(x : ℝ) : ℂ) + (↑(radius : ℝ) : ℂ) * neffSplitDirection right upper slope := by
  cases right <;> cases upper <;>
    apply Complex.ext <;> simp [rationalSplitVertex, neffSplitDirection, Complex.mul_re,
      Complex.mul_im, sub_eq_add_neg]

/-- The fully rational version of the panel Taylor sum on one side. -/
noncomputable def rationalContourPanelSum (q : GaussianRational[X]) (a b : GaussianRational)
    (count degree moment : ℕ) (t : ℕ → ℚ) : GaussianRational :=
  let numerator := X ^ moment * q.derivative
  ∑ i ∈ range count,
    quotientTaylorPanel numerator q (rationalPanelPoint a b (t i))
      (rationalPanelPoint a b (t (i + 1))) degree

/-- On a root-free contour the rational sum embeds into the analytic Taylor panel sum. -/
theorem rationalContourPanelSum_cast (q : GaussianRational[X]) (a b : GaussianRational)
    (count degree moment : ℕ) (t : ℕ → ℚ)
    (hn : ∀ i < count, q.eval (rationalPanelPoint a b (t i)) ≠ 0) :
    GaussianRational.toComplex (rationalContourPanelSum q a b count degree moment t) =
      contourPanelSum (GaussianRational.toComplex a) (GaussianRational.toComplex b)
        (neffMomentIntegrand (q.map GaussianRational.toComplex) moment) count degree
        (fun i => (t i : ℝ)) := by
  dsimp only [rationalContourPanelSum, contourPanelSum]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [gaussianRationalTaylorPanel_eq_integral _ _ _ _ _ (hn i (mem_range.mp hi)),
    rationalPanelPoint_cast, rationalPanelPoint_cast]
  simp only [Polynomial.map_mul, Polynomial.map_pow, map_X, ← derivative_map, eval_mul, eval_pow,
    eval_X, mul_div_assoc]
  rfl

/-- Use exact rational Taylor terms and the rational approximation of the normalization constant. -/
noncomputable def rationalSplitMoment (q : GaussianRational[X]) (right : Bool) (x slope : ℚ)
    (denominator precision samples degree moment piTerms : ℕ) : GaussianRational :=
  let R := rationalGeometricRadius denominator precision samples
  let a : GaussianRational := ⟨x, 0⟩
  let b := rationalSplitVertex right (!right) x R slope
  let c := rationalSplitVertex right right x R slope
  let t := rationalRayParameter denominator precision samples
  let numerator :=
    rationalContourPanelSum q a b (samples + 1) degree moment t +
      rationalContourPanelSum q b c 16 degree moment (rationalUniformParameter 16) -
      rationalContourPanelSum q a c (samples + 1) degree moment t
  numerator / (⟨0, 2 * rationalPiApproximation piTerms⟩ : GaussianRational)


/-- Casting the rational computation gives exactly the approximating complex
panel sum divided by the chosen approximating normalization constant. -/
theorem rationalSplitMoment_cast (q : GaussianRational[X]) (right : Bool) (x slope : ℚ)
    {denominator : ℕ} (hden : 0 < denominator) (precision samples degree moment piTerms : ℕ)
    (havoid :
      let T := neffSplitTriangle right x (neffGeometricRadius denominator precision samples) slope
      let p := q.map GaussianRational.toComplex
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        p.eval (contourPoint T.first T.second t) ≠ 0 ∧
        p.eval (contourPoint T.second T.third t) ≠ 0 ∧
        p.eval (contourPoint T.first T.third t) ≠ 0) :
    GaussianRational.toComplex (rationalSplitMoment q right x slope denominator precision samples
      degree moment piTerms) =
      neffSplitIntegralPanels (q.map GaussianRational.toComplex) right x slope denominator precision
          samples degree moment /
        ((2 : ℂ) * (↑(rationalPiApproximation piTerms : ℝ) : ℂ) * Complex.I) := by
  let R := rationalGeometricRadius denominator precision samples
  let T := neffSplitTriangle right x (neffGeometricRadius denominator precision samples) slope
  let a : GaussianRational := ⟨x, 0⟩
  let b := rationalSplitVertex right (!right) x R slope
  let c := rationalSplitVertex right right x R slope
  let t := rationalRayParameter denominator precision samples
  let p := q.map GaussianRational.toComplex
  have ha : GaussianRational.toComplex a = T.first := by
    apply Complex.ext <;> simp [a, T, neffSplitTriangle]
  have hR : Complex.ofReal (R : ℝ) = Complex.ofReal (neffGeometricRadius denominator precision
    samples) :=
    congrArg Complex.ofReal (rationalGeometricRadius_cast denominator precision samples)
  have hb : GaussianRational.toComplex b = T.second := by
    rw [show b = rationalSplitVertex right (!right) x R slope from rfl, rationalSplitVertex_cast]
    rw [hR]
    rfl
  have hc : GaussianRational.toComplex c = T.third := by
    rw [show c = rationalSplitVertex right right x R slope from rfl, rationalSplitVertex_cast]
    rw [hR]
    rfl
  have hn (a b : GaussianRational) (t : ℚ)
      (h : p.eval (contourPoint (GaussianRational.toComplex a) (GaussianRational.toComplex
        b) t) ≠ 0) :
      q.eval (rationalPanelPoint a b t) ≠ 0 := by
    intro hq
    have he := Polynomial.eval_map_apply GaussianRational.toComplex (rationalPanelPoint a b t)
      (p := q)
    rw [rationalPanelPoint_cast, hq, map_zero] at he
    exact h he
  obtain ⟨_, _, ht, _⟩ := neffRayParameter_spec hden precision samples
  obtain ⟨_, _, hu, _⟩ := uniformContourParameter_spec (by decide : 0 < 16)
  have htr (i : ℕ) (hi : i < samples + 1) : (t i : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp [t]
    rw [rationalRayParameter_cast]
    exact ht i hi.le
  have hur (i : ℕ) (hi : i < 16) : (rationalUniformParameter 16 i : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    rw [rationalUniformParameter_cast]
    exact hu i hi.le
  have hna (i : ℕ) (hi : i < samples + 1) : q.eval (rationalPanelPoint a b (t i)) ≠ 0 := by
    apply hn
    rw [ha, hb]
    exact (havoid _ (htr i hi)).1
  have hnb (i : ℕ) (hi : i < 16) :
      q.eval (rationalPanelPoint b c (rationalUniformParameter 16 i)) ≠ 0 := by
    apply hn
    rw [hb, hc]
    exact (havoid _ (hur i hi)).2.1
  have hnc (i : ℕ) (hi : i < samples + 1) : q.eval (rationalPanelPoint a c (t i)) ≠ 0 := by
    apply hn
    rw [ha, hc]
    exact (havoid _ (htr i hi)).2.2
  have hconst :
      GaussianRational.toComplex (⟨0, 2 * rationalPiApproximation piTerms⟩ : GaussianRational) =
        (2 : ℂ) * (↑(rationalPiApproximation piTerms : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  change GaussianRational.toComplex ((rationalContourPanelSum q a b _ _ moment t +
    rationalContourPanelSum q b c _ _ moment (rationalUniformParameter 16) -
    rationalContourPanelSum q a c _ _ moment t) / _) = _
  simp only [map_div₀, map_add, map_sub, hconst,
    rationalContourPanelSum_cast q a b _ _ moment t hna,
    rationalContourPanelSum_cast q b c _ _ moment (rationalUniformParameter 16) hnb,
    rationalContourPanelSum_cast q a c _ _ moment t hnc, ha, hb, hc,
    t, rationalRayParameter_cast, rationalUniformParameter_cast, neffSplitIntegralPanels, T]

end PolynomialSystems
