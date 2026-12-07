import SchubertSandwich.PolynomialSystems.Elimination.SamplingInputMagnitude
import SchubertSandwich.PolynomialSystems.Elimination.ResultantReadoutMagnitude
import SchubertSandwich.PolynomialSystems.Elimination.SamplingShape

/-! # Integer size of every sampled resultant coefficient -/

namespace PolynomialSystems

open MvPolynomial
variable {K : Type*} [CommRing K] [Nontrivial K] {m n d : ℕ}

/-- This weight bounds the feasibility deformation coefficients. -/
abbrev samplingLineWeight (m n B : ℕ) : ℕ :=
  2 * (B + 1) + (1 + (n + 1) * (6 * m + 3) ^ (n + 1))

/-- This weight bounds the selected coefficients of the symbolic resultant. -/
abbrev samplingResultantWeight (m n d B : ℕ) : ℕ :=
  let N := resultantMatrixBound (n + 1) (sampleEquationDegree n d)
  let A := stationarityWeightBound (n + 1) (n + 1) d (samplingLineWeight m n B)
  N.factorial * (max (n + 2) ((2 * d * (n + 2)) * (2 * A + (n + 1)))) ^ N

private theorem stationarityWeightBound_mono {n d B k j : ℕ}
    (h : k ≤ j) (hBase : 0 < n * (d * B) ^ 2) :
    stationarityWeightBound n k d B ≤ stationarityWeightBound n j d B :=
  Nat.add_le_add
    (Nat.mul_le_mul (Nat.factorial_le (Nat.succ_le_succ h))
      (Nat.pow_le_pow_right hBase (Nat.succ_le_succ h)))
    (Nat.mul_le_mul_right _ h)

/-- The bound is uniform across all choices of active rows and of the three
coefficient readouts. -/
theorem sampleResultantCoefficient_weight_le (D : MagnitudeMeasure K)
    (g : Fin m → MvPolynomial (Fin n) K) (s : SamplingShape m n d) (B : ℕ)
    (hd : 1 < d) (hB : 1 ≤ B) (hDegree : ∀ i, (g i).totalDegree ≤ d - 1)
    (hg : ∀ i, (D.mvCoefficients (Fin n)).weight (g i) ≤ B) :
    (D.mvCoefficients (Option (Fin n))).weight (sampleResultantCoefficient g s) ≤
      samplingResultantWeight m n d B := by
  let a : Option (LiftedSignTest (Fin m)) → K := fun i => samplingRowValue i
  let T : Option (LiftedSignTest (Fin m)) → MvPolynomial (Fin (n + 1)) K :=
    fun i => diagonalMomentConstraint d (a i)
  let G := finiteLiftedSignTest g
  let S := addressedActiveSet s.rows
  let E := D.polyCoefficients
  let P := deformedStationarityLine (T none) G (a ∘ some) d S
  let Q : MvPolynomial (Fin (n + 1)) K := negativePurePowers (2 * d * (1 + (n + 1)))
  let H := samplingLineWeight m n B
  let A := stationarityWeightBound (n + 1) (n + 1) d H
  have hTD (i) : (T i).totalDegree ≤ d := diagonalMomentConstraint_degree_le _ _
  have hTW (i) : (D.mvCoefficients (Fin (n + 1))).weight (T i) ≤ 1 + (n + 1) * (6 * m + 3) ^ (n +
    1) :=
    diagonalMomentConstraint_weight_le D d (a i) _ (by omega)
      ((D.weight_natCast_le _).trans (samplingRowValue_le i))
  have hG (i) : (G i).totalDegree ≤ d :=
    (finiteLiftedSignTest_degree_le g hDegree i).trans (Nat.sub_add_cancel (by omega : 1 ≤ d)).le
  have hL (i) : (polynomialLine (G i) (T (some i))).totalDegree ≤ d :=
    polynomialLine_totalDegree_le _ _ d (hG i) (hTD (some i))
  have hLW (i) : (E.mvCoefficients (Fin (n + 1))).weight (polynomialLine (G i) (T (some i))) ≤ H :=
    (polynomialLine_weight_le D _ _).trans
      (Nat.add_le_add (Nat.mul_le_mul_left _ (finiteLiftedSignTest_weight_le D g B hB hg i)) (hTW
        (some i)))
  have hFD : (map Polynomial.C (T none)).totalDegree ≤ d :=
    (totalDegree_map_le Polynomial.C (T none)).trans (hTD none)
  have hFW : (E.mvCoefficients (Fin (n + 1))).weight (map Polynomial.C (T none)) ≤ H :=
    (D.mvWeight_map_le E _ (fun r => (D.polyWeight_C r).le) _).trans
      ((hTW none).trans (Nat.le_add_left _ _))
  have hk : S.card ≤ n + 1 := addressedActiveSet_card_le s.rows
  have hP : P.totalDegree ≤ 2 * d * (n + 2) :=
    (stationarityPolynomial_totalDegree_le _ _ S d hFD (fun i _ => hL i)).trans
      (Nat.mul_le_mul_left _ (by omega))
  have hPA : (E.mvCoefficients (Fin (n + 1))).weight P ≤ A := by
    have h := stationarityPolynomial_weight_le E (map Polynomial.C (T none))
      (fun i => polynomialLine (G i) (T (some i))) S d H hFD hFW (fun i _ => hL i) (fun i _ => hLW
        i)
    rw [Fintype.card_fin] at h
    have hH : 0 < H := by dsimp [H, samplingLineWeight]; omega
    exact h.trans (stationarityWeightBound_mono hk (Nat.mul_pos (Nat.succ_pos _)
      (Nat.pow_pos (Nat.mul_pos (by omega) hH))))
  have hQD : Q.totalDegree ≤ 2 * d * (n + 2) := by
    change (-∑ j : Fin (n + 1), X j ^ (2 * d * (1 + (n + 1))) : MvPolynomial (Fin (n + 1))
      K).totalDegree ≤ _
    rw [totalDegree_neg]
    apply totalDegree_finsetSum_le
    intro j _
    apply ((isHomogeneous_X_pow j _).totalDegree_le).trans
    rw [show 1 + (n + 1) = n + 2 by omega]
  exact projectedGradientCoefficient_weight_le D P Q (sampleEquationDegree n d)
    (2 * d * (n + 2)) A (n + 1) _ _ _ hP hQD hPA (negativePurePowers_weight_le D _)

end PolynomialSystems
