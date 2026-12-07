import SchubertSandwich.PolynomialSystems.Elimination.CoefficientDegrees
import SchubertSandwich.PolynomialSystems.Elimination.DeformedStationarityLine

/-! # The parameter degree of a polynomial stationarity pencil -/

namespace PolynomialSystems

open MvPolynomial
open scoped Classical

variable {σ ι K : Type*} [CommRing K] [Fintype σ]

omit [Fintype σ] in
private theorem coefficientDegree_det {τ : Type*} [Fintype τ] [DecidableEq τ]
    (M : Matrix τ τ (MvPolynomial σ (Polynomial K))) (B : ℕ)
    (hM : ∀ i j, HasCoefficientDegreeBound (M i j) B) :
    HasCoefficientDegreeBound M.det (Fintype.card τ * B) := by
  rw [Matrix.det_apply]
  apply HasCoefficientDegreeBound.sum
  intro π _
  have h := HasCoefficientDegreeBound.prod Finset.univ (fun i => M (π i) i)
    (fun _ => B) (fun i _ => hM _ _)
  intro e
  rw [coeff_smul]
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id] using h e

omit [Fintype σ] in
private theorem polynomialLine_coefficientDegree (p q : MvPolynomial σ K) :
    HasCoefficientDegreeBound (polynomialLine p q) 1 := by
  have h := HasCoefficientDegreeBound.C (σ := σ) (Polynomial.X : Polynomial K)
    Polynomial.natDegree_X_le
  unfold polynomialLine
  simpa only [Nat.max_self, Nat.add_zero, max_eq_right (Nat.zero_le _)] using
    (HasCoefficientDegreeBound.map_C p).add (h.mul
      ((HasCoefficientDegreeBound.map_C q).sub (HasCoefficientDegreeBound.map_C p)))

/-- Once each constraint depends affinely on the parameter, the stationarity
coefficients have parameter degree at most twice the active matrix order. -/
theorem stationarityPoly_affineParamDegree
    (f : MvPolynomial σ K) (g h : ι → MvPolynomial σ K) (D : Finset ι) :
    ∀ e, ((stationarityPolynomial (map Polynomial.C f) (fun i => polynomialLine (g i) (h i))
      D).coeff e).natDegree ≤
      2 * (D.card + 1) := by
  let F := map Polynomial.C f
  let G := fun i => polynomialLine (g i) (h i)
  let P := stationarityGradientMatrix F G D
  have hP (i j) : HasCoefficientDegreeBound (P i j) 1 := by
    apply HasCoefficientDegreeBound.pderiv
    cases i with
    | none => exact (HasCoefficientDegreeBound.map_C f).mono (by decide)
    | some i => exact polynomialLine_coefficientDegree (g i.val) (h i.val)
  let M := P * P.transpose
  have hM (i j) : HasCoefficientDegreeBound (M i j) 2 := by
    rw [show M i j = ∑ k, P i k * P j k from rfl]
    exact HasCoefficientDegreeBound.sum _ _ (fun k _ => (hP i k).mul (hP j k))
  have hDet : HasCoefficientDegreeBound M.det (2 * (D.card + 1)) := by
    simpa only [Fintype.card_option, Fintype.card_coe, Nat.mul_comm] using coefficientDegree_det M
      2 hM
  have hSum : HasCoefficientDegreeBound (∑ i ∈ D, (G i) ^ 2) (2 * (D.card + 1)) := by
    apply HasCoefficientDegreeBound.sum
    intro i _
    exact ((polynomialLine_coefficientDegree (g i) (h i)).pow 2).mono
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  change HasCoefficientDegreeBound (M.det + ∑ i ∈ D, (G i) ^ 2) _
  simpa only [Nat.max_self] using hDet.add hSum

end PolynomialSystems
