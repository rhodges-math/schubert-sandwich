import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.Symbolic.Numerators
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Symbolic.FrameBounds
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Poly.GridMagnitude

/-! # Degree and sample bit bounds for all tagged Sturm matrices -/

namespace PolynomialSystems

open Polynomial Matrix
open scoped Polynomial

namespace SturmMatrixTag

variable {R : Type*} [CommRing R]

/-- Each tagged matrix entry has coefficient degree at most the common input bound. -/
theorem matrix_degree_le (D : DegreeMeasure R) (t : SturmMatrixTag)
    (p q : R[X]) (B : ℕ) (hp : D.polyCoeffDegree p ≤ B) (hq : D.polyCoeffDegree q ≤ B)
    (slot : ℕ) (i j : Fin t.order) :
    D.degree (t.matrix p q slot i j) ≤ B := by
  change D.degree ((t.entry slot i.val j.val).read p q) ≤ B
  cases t.entry slot i.val j.val with
  | zero => simpa only [CoefficientSource.read, D.degree_zero] using Nat.zero_le B
  | one => simpa only [CoefficientSource.read, D.degree_one] using Nat.zero_le B
  | left k => exact (D.polyCoeff_degree_le p k).trans hp
  | right k => exact (D.polyCoeff_degree_le q k).trans hq

/-- The determinant of the tagged matrix has degree at most its order times the entry degree
bound. -/
theorem det_degree_le (D : DegreeMeasure R) (t : SturmMatrixTag) (p q : R[X]) (B : ℕ)
    (hp : D.polyCoeffDegree p ≤ B) (hq : D.polyCoeffDegree q ≤ B) (slot : ℕ) :
    D.degree (t.matrix p q slot).det ≤ t.order * B := by
  simpa only [Fintype.card_fin] using
    D.degree_det_le (t.matrix p q slot) B (matrix_degree_le D t p q B hp hq slot)

/-- Each tagged matrix entry has weight at most the common input weight bound. -/
theorem matrix_weight_le (D : MagnitudeMeasure R) (t : SturmMatrixTag) (p q : R[X]) (B : ℕ)
    (hB : 1 ≤ B) (hp : D.polyCoefficients.weight p ≤ B) (hq : D.polyCoefficients.weight q ≤ B)
    (slot : ℕ) (i j : Fin t.order) :
    D.weight (t.matrix p q slot i j) ≤ B := by
  change D.weight ((t.entry slot i.val j.val).read p q) ≤ B
  cases t.entry slot i.val j.val with
  | zero => simpa only [CoefficientSource.read, D.weight_zero] using Nat.zero_le B
  | one => simpa only [CoefficientSource.read, D.weight_one] using hB
  | left k => exact (D.polyWeight_coeff_le p k).trans hp
  | right k => exact (D.polyWeight_coeff_le q k).trans hq

/-- The determinant weight is at most the factorial of its order times the entry weight bound raised
to that order. -/
theorem det_weight_le (D : MagnitudeMeasure R) (t : SturmMatrixTag) (p q : R[X]) (B : ℕ)
    (hB : 1 ≤ B) (hp : D.polyCoefficients.weight p ≤ B) (hq : D.polyCoefficients.weight q ≤ B)
    (slot : ℕ) : D.weight (t.matrix p q slot).det ≤ t.order.factorial * B ^ t.order := by
  simpa only [Fintype.card_fin] using
    D.weight_det_le (t.matrix p q slot) B (matrix_weight_le D t p q B hB hp hq slot)

/-- The matrix determinant exponent is uniform across all ordinary and replaced columns. -/
theorem det_weight_exponent (D : MagnitudeMeasure R) (t : SturmMatrixTag) (p q : R[X]) (W : ℕ)
    (hp : D.polyCoefficients.weight p ≤ 2 ^ W) (hq : D.polyCoefficients.weight q ≤ 2 ^ W)
    (slot : ℕ) : D.weight (t.matrix p q slot).det ≤ 2 ^ (t.order * t.order + W * t.order) := by
  let s := t.order
  have h := det_weight_le D t p q (2 ^ W) (Nat.two_pow_pos _) hp hq slot
  apply h.trans
  change s.factorial * (2 ^ W) ^ s ≤ 2 ^ (s * s + W * s)
  rw [pow_add, pow_mul (2 : ℕ) W s]
  apply Nat.mul_le_mul_right
  rw [pow_mul]
  exact (Nat.factorial_le_pow s).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)

/-- The coefficient weight bound and consecutive sample grid give a single
sample exponent for the whole tagged frame. -/
theorem sampleAbs_le {vars : ℕ} (base : ℕ) (hb : 1 < base)
    (t : SturmMatrixTag) (p q : (MvPolynomial (Fin vars) ℤ)[X]) (B W slot : ℕ)
    (hp : (mvTotalDegreeMeasure (Fin vars) ℤ).polyCoeffDegree p ≤ B)
    (hq : (mvTotalDegreeMeasure (Fin vars) ℤ).polyCoeffDegree q ≤ B)
    (hB : t.order * B < base)
    (hpW : ((intMagnitudeMeasure.mvCoefficients _).polyCoefficients).weight p ≤ 2 ^ W)
    (hqW : ((intMagnitudeMeasure.mvCoefficients _).polyCoefficients).weight q ≤ 2 ^ W)
    (i : Fin (base ^ vars)) :
    |(radixMatrixSample base (t.matrix p q slot) (i.val : ℤ)).det| ≤
      2 ^ (t.order * t.order + W * t.order + (base ^ vars) ^ 2) := by
  have hd := (det_degree_le (mvTotalDegreeMeasure (Fin vars) ℤ) t p q B hp hq slot).trans_lt hB
  have hw := det_weight_exponent (intMagnitudeMeasure.mvCoefficients _) t p q W hpW hqW slot
  exact radixGridSampleAbs_le base hb _ hd _ hw i

end SturmMatrixTag

end PolynomialSystems
