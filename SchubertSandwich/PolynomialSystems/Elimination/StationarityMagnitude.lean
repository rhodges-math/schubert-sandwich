import SchubertSandwich.PolynomialSystems.Elimination.MagnitudeSubstitution
import SchubertSandwich.PolynomialSystems.Elimination.DeformedStationarityLine

/-! # Magnitude bounds for the active-row stationarity polynomial -/

namespace PolynomialSystems

open MvPolynomial
open scoped Classical
variable {R σ ι : Type*} [CommRing R]

/-- The two polynomials bound the weight of the feasibility line. -/
theorem polynomialLine_weight_le (D : MagnitudeMeasure R) (p q : MvPolynomial σ R) :
    (D.polyCoefficients.mvCoefficients σ).weight (polynomialLine p q) ≤
      2 * (D.mvCoefficients σ).weight p + (D.mvCoefficients σ).weight q := by
  let W := D.polyCoefficients
  let E := W.mvCoefficients σ
  have hp : E.weight (map Polynomial.C p) ≤ (D.mvCoefficients σ).weight p :=
    D.mvWeight_map_le W Polynomial.C (fun r => (D.polyWeight_C r).le) p
  have hq : E.weight (map Polynomial.C q) ≤ (D.mvCoefficients σ).weight q :=
    D.mvWeight_map_le W Polynomial.C (fun r => (D.polyWeight_C r).le) q
  have hx : E.weight (C Polynomial.X) = 1 := (W.mvWeight_C _).trans D.polyWeight_X
  have hSub := (E.weight_sub_le (map Polynomial.C q) (map Polynomial.C p)).trans (Nat.add_le_add
    hq hp)
  have hProduct := (E.weight_mul (C Polynomial.X) (map Polynomial.C q - map Polynomial.C p)).trans
    (Nat.mul_le_mul hx.le hSub)
  change E.weight (map Polynomial.C p + C Polynomial.X * (map Polynomial.C q - map Polynomial.C
    p)) ≤ _
  apply (E.weight_add _ _).trans
  exact (Nat.add_le_add hp hProduct).trans_eq (by rw [Nat.one_mul, Nat.two_mul]; ac_rfl)

/-- An upper bound from the Gram determinant and the sum of squared constraints. -/
abbrev stationarityWeightBound (n k deg B : ℕ) : ℕ :=
  (k + 1).factorial * (n * (deg * B) ^ 2) ^ (k + 1) + k * B ^ 2

/-- The stationarity weight accounts for the Gram determinant and the active squares. -/
theorem stationarityPolynomial_weight_le [Fintype σ]
    (D : MagnitudeMeasure R) (f : MvPolynomial σ R) (g : ι → MvPolynomial σ R)
    (S : Finset ι) (d B : ℕ) (hfd : f.totalDegree ≤ d) (hf : (D.mvCoefficients σ).weight f ≤ B)
    (hgd : ∀ i ∈ S, (g i).totalDegree ≤ d) (hg : ∀ i ∈ S, (D.mvCoefficients σ).weight (g i) ≤ B) :
    (D.mvCoefficients σ).weight (stationarityPolynomial f g S) ≤
      stationarityWeightBound (Fintype.card σ) S.card d B := by
  let E := D.mvCoefficients σ
  let A := stationarityGradientMatrix f g S
  have hA (i j) : E.weight (A i j) ≤ d * B := by
    apply (D.mvWeight_pderiv_le _ _).trans
    cases i with
    | none => exact Nat.mul_le_mul hfd hf
    | some i => exact Nat.mul_le_mul (hgd i.val i.property) (hg i.val i.property)
  let G := A * A.transpose
  have hG (i j) : E.weight (G i j) ≤ Fintype.card σ * (d * B) ^ 2 := by
    rw [show G i j = ∑ t, A i t * A j t from rfl]
    calc
      _ ≤ ∑ t, E.weight (A i t * A j t) := E.weight_sum_le _ _
      _ ≤ ∑ _ : σ, (d * B) ^ 2 := Finset.sum_le_sum (fun t _ =>
        (E.weight_mul _ _).trans (by rw [pow_two]; exact Nat.mul_le_mul (hA i t) (hA j t)))
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
  have hS : E.weight (∑ i ∈ S, g i ^ 2) ≤ S.card * B ^ 2 := by
    calc
      _ ≤ ∑ i ∈ S, E.weight (g i ^ 2) := E.weight_sum_le _ _
      _ ≤ ∑ _ ∈ S, B ^ 2 := Finset.sum_le_sum (fun i hi =>
        (E.weight_pow_le _ _).trans (Nat.pow_le_pow_left (hg i hi) _))
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  apply (E.weight_add G.det _).trans
  have hDet := E.weight_det_le G (Fintype.card σ * (d * B) ^ 2) hG
  rw [Fintype.card_option, Fintype.card_coe] at hDet
  exact Nat.add_le_add hDet hS

end PolynomialSystems
