import SchubertSandwich.PolynomialSystems.Elimination.CoefficientDegreeOperations
import SchubertSandwich.PolynomialSystems.Elimination.DeformedStationarityLine

/-! # The degree in base variables of the stationarity construction -/

namespace PolynomialSystems

open MvPolynomial
open scoped Classical

variable {R σ ι : Type*} [CommRing R]

/-- Interpolation changes the degree in the line parameter while preserving a
common cap on the degrees of the original coefficients. -/
theorem polynomialLine_baseDegree_le (D : DegreeMeasure R) (p q : MvPolynomial σ R)
    {B : ℕ} (hp : D.mvCoeffDegree p ≤ B) (hq : D.mvCoeffDegree q ≤ B) :
    D.polyCoefficients.mvCoeffDegree (polynomialLine p q) ≤ B := by
  let W := D.polyCoefficients
  let E := W.mvCoefficients σ
  have hP : E.degree (map Polynomial.C p) ≤ B :=
    (D.mvCoeffDegree_map_le W Polynomial.C D.polyCoeffDegree_const_le p).trans hp
  have hQ : E.degree (map Polynomial.C q) ≤ B :=
    (D.mvCoeffDegree_map_le W Polynomial.C D.polyCoeffDegree_const_le q).trans hq
  have hX : E.degree (C Polynomial.X) = 0 := Nat.eq_zero_of_le_zero
    ((W.mvCoeffDegree_const_le Polynomial.X).trans_eq (D.polyCoeffDegree_X))
  have hDiff : E.degree (map Polynomial.C q - map Polynomial.C p) ≤ B :=
    (E.degree_sub _ _).trans (max_le hQ hP)
  have hMul : E.degree (C Polynomial.X * (map Polynomial.C q - map Polynomial.C p)) ≤ B := by
    exact (E.degree_mul _ _).trans (by rw [hX, Nat.zero_add]; exact hDiff)
  exact (E.degree_add _ _).trans (max_le hP hMul)

/-- The Gram determinant uses at most twice the order of the active matrix
many input coefficients in a single product. -/
theorem stationarityPolynomial_baseDegree_le [Fintype σ]
    (D : DegreeMeasure R) (f : MvPolynomial σ R) (g : ι → MvPolynomial σ R)
    (S : Finset ι) (B : ℕ) (hf : D.mvCoeffDegree f ≤ B) (hg : ∀ i ∈ S, D.mvCoeffDegree (g i) ≤ B) :
    D.mvCoeffDegree (stationarityPolynomial f g S) ≤ (S.card + 1) * (2 * B) := by
  let E := D.mvCoefficients σ
  let A := stationarityGradientMatrix f g S
  have hA (i j) : E.degree (A i j) ≤ B := by
    apply (D.mvCoeffDegree_pderiv_le _ _).trans
    cases i with
    | none => exact hf
    | some i => exact hg i.val i.property
  let M := A * A.transpose
  have hM (i j) : E.degree (M i j) ≤ 2 * B := by
    rw [show M i j = ∑ k, A i k * A j k from rfl, Nat.two_mul]
    apply E.degree_sum_le
    intro k _
    exact (E.degree_mul _ _).trans (Nat.add_le_add (hA i k) (hA j k))
  have hDet : E.degree M.det ≤ (S.card + 1) * (2 * B) := by
    simpa only [Fintype.card_option, Fintype.card_coe] using E.degree_det_le M (2 * B) hM
  have hSum : E.degree (∑ i ∈ S, g i ^ 2) ≤ (S.card + 1) * (2 * B) := by
    apply E.degree_sum_le
    intro i hi
    exact ((E.degree_pow _ _).trans (Nat.mul_le_mul_left _ (hg i hi))).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  exact (E.degree_add _ _).trans (max_le hDet hSum)

end PolynomialSystems
