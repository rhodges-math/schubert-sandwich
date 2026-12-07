import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Splitting.FractionPanel
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Rational.Quadrature
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.MachinFraction

/-! # Unreduced rational panel coordinates and the oriented contour moment -/

namespace PolynomialSystems

open Polynomial Finset
open scoped Polynomial BigOperators

namespace GaussianFraction

/-- A real rational number stored with one prescribed positive denominator. -/
def realQuotient (num : ℤ) (den : ℕ) (h : 0 < den) : GaussianFraction :=
  ⟨num, 0, den, h⟩

/-- The real fraction record evaluates to the embedded rational quotient. -/
@[simp] theorem realQuotient_value (num : ℤ) (den : ℕ) (h : 0 < den) :
    (realQuotient num den h).value = algebraMap ℚ GaussianRational ((num : ℚ) / den) := by
  apply QuadraticAlgebra.ext
  · rw [QuadraticAlgebra.algebraMap_re]
    rfl
  · rw [QuadraticAlgebra.algebraMap_im]
    change (0 : ℚ) / den = 0
    exact zero_div _

end GaussianFraction

/-- Start at a dyadic radius and raise the rational geometric multiplier to the panel index. -/
def fractionGeometricRadius (denominator : ℕ) (h : 0 < denominator) (precision step : ℕ) :
    GaussianFraction :=
  (GaussianFraction.realQuotient 1 (2 ^ precision) (Nat.two_pow_pos _)).mul
    ((GaussianFraction.realQuotient ((denominator : ℤ) + 1) denominator h).pow step)

/-- The geometric radius record represents the corresponding exact rational panel radius. -/
theorem fractionGeometricRadius_value (denominator : ℕ) (h : 0 < denominator)
    (precision step : ℕ) :
    (fractionGeometricRadius denominator h precision step).value =
      algebraMap ℚ GaussianRational (rationalGeometricRadius denominator precision step) := by
  have hdyadic : (1 : ℚ) / ((2 ^ precision : ℕ) : ℚ) = (1 / 2) ^ precision := by
    rw [Nat.cast_pow, Nat.cast_ofNat, div_pow, one_pow]
  have hm : (↑((denominator : ℤ) + 1) : ℚ) / denominator = 1 + 1 / denominator := by
    have hn : (denominator : ℚ) ≠ 0 := by exact_mod_cast h.ne'
    push_cast
    field_simp
  simp only [fractionGeometricRadius, GaussianFraction.value_mul, GaussianFraction.value_pow,
    GaussianFraction.realQuotient_value, ← map_pow, ← map_mul, rationalGeometricRadius,
    Int.cast_one, hdyadic, hm]

/-- Normalize each slanted-side radius by the common final radius. -/
def fractionRayParameter (denominator : ℕ) (h : 0 < denominator)
    (precision samples index : ℕ) : GaussianFraction :=
  if index = 0 then GaussianFraction.ofInt 0 0
  else (fractionGeometricRadius denominator h precision (index - 1)).mul
    (fractionGeometricRadius denominator h precision samples).inv

/-- The ray parameter record represents the rational interpolation parameter. -/
theorem fractionRayParameter_value (denominator : ℕ) (h : 0 < denominator)
    (precision samples index : ℕ) :
    (fractionRayParameter denominator h precision samples index).value =
      algebraMap ℚ GaussianRational (rationalRayParameter denominator precision samples index) := by
  unfold fractionRayParameter rationalRayParameter
  split
  · apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero]
  · rw [GaussianFraction.value_mul, GaussianFraction.value_inv, fractionGeometricRadius_value,
      fractionGeometricRadius_value, map_div₀, div_eq_mul_inv]

/-- Compute the endpoint from the starting vertex and the side parameter. -/
def fractionContourPoint (a b t : GaussianFraction) : GaussianFraction :=
  a.add (t.mul (b.add a.neg))

/-- The fraction arithmetic gives the point on the segment at the specified rational parameter. -/
theorem fractionContourPoint_value (a b t : GaussianFraction) (x : ℚ)
    (h : t.value = algebraMap ℚ GaussianRational x) :
    (fractionContourPoint a b t).value = rationalPanelPoint a.value b.value x := by
  simp only [fractionContourPoint, GaussianFraction.value_add, GaussianFraction.value_mul,
    GaussianFraction.value_neg, h, rationalPanelPoint, sub_eq_add_neg]
  rfl

/-- Compose the common radius, slope, and real center to obtain one oriented vertex. -/
def fractionSplitVertex (right upper : Bool) (center radius slope : GaussianFraction) :
    GaussianFraction :=
  (center.add (if right then radius else radius.neg)).add
    ((GaussianFraction.ofInt 0 (if upper then 1 else -1)).mul (radius.mul slope))

/-- The three real fractions determine the exact oriented split contour vertex. -/
theorem fractionSplitVertex_value (right upper : Bool) (center radius slope : GaussianFraction)
    (x R s : ℚ) (hc : center.value = algebraMap ℚ GaussianRational x)
    (hr : radius.value = algebraMap ℚ GaussianRational R)
    (hs : slope.value = algebraMap ℚ GaussianRational s) :
    (fractionSplitVertex right upper center radius slope).value =
      rationalSplitVertex right upper x R s := by
  cases right <;> cases upper <;> apply QuadraticAlgebra.ext <;>
    simp [fractionSplitVertex, hc, hr, hs, rationalSplitVertex, sub_eq_add_neg]

/-- Exact denominator-cleared evaluation of every Taylor panel on one side. -/
noncomputable def fractionContourPanelSum (p q : GaussianScaledPolynomial)
    (a b : GaussianFraction) (count pDegree qDegree order : ℕ) (t : ℕ → GaussianFraction) :
    GaussianFraction :=
  GaussianFraction.sumBank fun j : Fin count =>
    fractionTaylorPanel p q (fractionContourPoint a b (t j.val))
      (fractionContourPoint a b (t (j.val + 1))) pDegree qDegree order

private theorem fractionContourPanelSum_value {p q : GaussianScaledPolynomial}
    (a b : GaussianFraction) (count order moment : ℕ) {pDegree qDegree : ℕ}
    (hp : p.numerator.natDegree ≤ pDegree) (hq : q.numerator.natDegree ≤ qDegree)
    (hpv : p.value = X ^ moment * q.value.derivative)
    (t : ℕ → GaussianFraction) (u : ℕ → ℚ) (hu : ∀ i, (t i).value = algebraMap ℚ GaussianRational
      (u i)) :
    (fractionContourPanelSum p q a b count pDegree qDegree order t).value =
      rationalContourPanelSum q.value a.value b.value count order moment u := by
  rw [fractionContourPanelSum, GaussianFraction.value_sumBank, rationalContourPanelSum]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  rw [fractionTaylorPanel_value _ _ order hp hq, hpv, fractionContourPoint_value _ _ _ _ (hu _),
    fractionContourPoint_value _ _ _ _ (hu _)]

/-- The exact rational moment uses the oriented three sides and the finite Machin normalization. -/
noncomputable def fractionSplitMoment (p q : GaussianScaledPolynomial) (right : Bool)
    (center slope : GaussianFraction) (denominator : ℕ) (h : 0 < denominator)
    (precision samples pDegree qDegree order piTerms piDepth : ℕ) : GaussianFraction :=
  let R := fractionGeometricRadius denominator h precision samples
  let left := fractionSplitVertex right (!right) center R slope
  let last := fractionSplitVertex right right center R slope
  let t := fractionRayParameter denominator h precision samples
  let vertical := fun i : ℕ => GaussianFraction.realQuotient (i : ℤ) 16 (by decide)
  let a := fractionContourPanelSum p q center left (samples + 1) pDegree qDegree order t
  let b := fractionContourPanelSum p q left last 16 pDegree qDegree order vertical
  let c := fractionContourPanelSum p q center last (samples + 1) pDegree qDegree order t
  let norm := (GaussianFraction.ofInt 0 2).mul (machinPiFraction piTerms piDepth)
  ((a.add b).add c.neg).mul norm.inv

/-- The fraction record computes precisely the rational moment used in the recovery proof. -/
theorem fractionSplitMoment_value {p q : GaussianScaledPolynomial} (right : Bool)
    (center slope : GaussianFraction) (x s : ℚ)
    (hc : center.value = algebraMap ℚ GaussianRational x)
    (hs : slope.value = algebraMap ℚ GaussianRational s)
    (denominator : ℕ) (h : 0 < denominator)
    (precision samples order moment piTerms piDepth : ℕ) {pDegree qDegree : ℕ}
    (hp : p.numerator.natDegree ≤ pDegree) (hq : q.numerator.natDegree ≤ qDegree)
    (hpv : p.value = X ^ moment * q.value.derivative) (hpi : piTerms ≤ 2 ^ piDepth) :
    (fractionSplitMoment p q right center slope denominator h precision samples
      pDegree qDegree order piTerms piDepth).value =
      rationalSplitMoment q.value right x s denominator precision samples order moment piTerms := by
  let R := fractionGeometricRadius denominator h precision samples
  let t := fractionRayParameter denominator h precision samples
  let vertical := fun i : ℕ => GaussianFraction.realQuotient (i : ℤ) 16 (by decide)
  let u := rationalRayParameter denominator precision samples
  have hR := fractionGeometricRadius_value denominator h precision samples
  have hparam (i : ℕ) : (t i).value = algebraMap ℚ GaussianRational (u i) :=
    fractionRayParameter_value denominator h precision samples i
  have hvert (i : ℕ) : (vertical i).value = algebraMap ℚ GaussianRational (rationalUniformParameter
    16 i) := by
    simp [vertical, rationalUniformParameter]
  have hnorm : ((GaussianFraction.ofInt 0 2).mul (machinPiFraction piTerms piDepth)).value =
      (⟨0, 2 * rationalPiApproximation piTerms⟩ : GaussianRational) := by
    rw [GaussianFraction.value_mul, GaussianFraction.value_ofInt, machinPiFraction_value _ _ hpi]
    apply QuadraticAlgebra.ext <;> simp
  simp only [fractionSplitMoment, GaussianFraction.value_mul, GaussianFraction.value_add,
    GaussianFraction.value_neg, GaussianFraction.value_inv, hnorm]
  rw [fractionContourPanelSum_value _ _ _ order moment hp hq hpv _ _ hparam,
    fractionContourPanelSum_value _ _ _ order moment hp hq hpv _ _ hvert,
    fractionContourPanelSum_value _ _ _ order moment hp hq hpv _ _ hparam]
  rw [fractionSplitVertex_value _ _ _ _ _ _ _ _ hc hR hs,
    fractionSplitVertex_value _ _ _ _ _ _ _ _ hc hR hs, hc]
  have hx : (algebraMap ℚ GaussianRational) x = (⟨x, 0⟩ : GaussianRational) := by
    apply QuadraticAlgebra.ext <;> simp
  simp only [rationalSplitMoment, sub_eq_add_neg, div_eq_mul_inv, u, hx]

end PolynomialSystems
