import SchubertSandwich.PolynomialSystems.Elimination.GradientResultantBaseDegree
import SchubertSandwich.PolynomialSystems.Elimination.SamplingShape

/-! # Base degrees of all sampling resultants -/

namespace PolynomialSystems

open MvPolynomial

variable {K : Type*} [CommRing K] {m n d : ℕ}

private theorem finiteLiftedSignTest_baseDegree_le (D : DegreeMeasure K)
    (g : Fin m → MvPolynomial (Fin n) K) (B : ℕ) (hg : ∀ i, D.mvCoeffDegree (g i) ≤ B)
    (test : LiftedSignTest (Fin m)) : D.mvCoeffDegree (finiteLiftedSignTest g test) ≤ B := by
  apply (D.mvCoeffDegree_rename_le _ _ (liftCoordinateEquiv n).injective).trans
  rcases test with ⟨a, negated⟩
  let E := D.mvCoefficients (Option (Fin n))
  let h : MvPolynomial (Option (Fin n)) K := match a with
    | none => X none - 1
    | some (j, i) =>
      let p := rename some (g i)
      if j = 0 then p else if j = 1 then X none * p - 1 else X none * p + 1
  have hX : E.degree (X none) = 0 := D.mvCoeffDegree_X none
  have hZero : E.degree 1 ≤ B := E.degree_one.le.trans (Nat.zero_le _)
  have hBound : E.degree h ≤ B := by
    cases a with
    | none =>
      exact (E.degree_sub _ _).trans (max_le (hX.le.trans (Nat.zero_le _)) hZero)
    | some a =>
      rcases a with ⟨j, i⟩
      let p := rename some (g i)
      have hp : E.degree p ≤ B := (D.mvCoeffDegree_rename_le (g i) _ (Option.some_injective
        _)).trans (hg i)
      have hMul : E.degree (X none * p) ≤ B :=
        (E.degree_mul _ _).trans (by rw [hX, Nat.zero_add]; exact hp)
      change E.degree (if j = 0 then p else if j = 1 then X none * p - 1 else X none * p + 1) ≤ B
      split
      · exact hp
      · split
        · exact (E.degree_sub _ _).trans (max_le hMul hZero)
        · exact (E.degree_add _ _).trans (max_le hMul hZero)
  change E.degree (liftedSignTest g (a, negated)) ≤ B
  cases negated
  · have he : liftedSignTest g (a, false) = h := by
      rcases a with _ | ⟨j, i⟩ <;> rfl
    rw [he]
    exact hBound
  · have he : liftedSignTest g (a, true) = -h := by
      rcases a with _ | ⟨j, i⟩ <;> rfl
    rw [he, E.degree_neg]
    exact hBound

private theorem diagonalMomentConstraint_baseDegree (D : DegreeMeasure K) (d : ℕ) (a : K)
    (ha : D.degree a = 0) : D.mvCoeffDegree (diagonalMomentConstraint (n := n) d a) = 0 := by
  let E := D.mvCoefficients (Fin n)
  apply Nat.eq_zero_of_le_zero
  change E.degree (1 + ∑ i : Fin n, C (a ^ (i.val + 1)) * X i ^ d) ≤ 0
  apply (E.degree_add _ _).trans
  refine max_le E.degree_one.le ?_
  apply E.degree_sum_le
  intro i _
  apply (E.degree_mul _ _).trans
  refine Nat.add_le_add (b := 0) (d := 0) ?_ ?_
  · exact (D.mvCoeffDegree_const_le _).trans ((D.degree_pow _ _).trans (by rw [ha, Nat.mul_zero]))
  · exact (E.degree_pow _ _).trans (by rw [show E.degree (X i) = 0 from D.mvCoeffDegree_X i,
    Nat.mul_zero])

private theorem negativePurePowers_baseDegree (D : DegreeMeasure K) (d : ℕ) :
    D.mvCoeffDegree (negativePurePowers (K := K) (n := n) d) = 0 := by
  let E := D.mvCoefficients (Fin n)
  apply Nat.eq_zero_of_le_zero
  change E.degree (-∑ i : Fin n, X i ^ d) ≤ 0
  rw [E.degree_neg]
  apply E.degree_sum_le
  intro i _
  exact (E.degree_pow _ _).trans (by rw [show E.degree (X i) = 0 from D.mvCoeffDegree_X i,
    Nat.mul_zero])

/-- The cap is the determinant dimension times the base degree of the
stationarity coefficients. -/
abbrev sampleBaseDegreeBound (n d B : ℕ) : ℕ :=
  resultantMatrixBound (n + 1) (sampleEquationDegree n d) * ((n + 2) * (2 * B))

/-- The base-coordinate degree of the selected resultant coefficient has a common cap. -/
theorem sampleResultantCoefficient_baseDegree_le (D : DegreeMeasure K)
    (g : Fin m → MvPolynomial (Fin n) K) (s : SamplingShape m n d) (B : ℕ)
    (hg : ∀ i, D.mvCoeffDegree (g i) ≤ B) :
    D.mvCoeffDegree (sampleResultantCoefficient g s) ≤ sampleBaseDegreeBound n d B := by
  let a : Option (LiftedSignTest (Fin m)) → K := fun i => samplingRowValue i
  let G := finiteLiftedSignTest g
  let f : MvPolynomial (Fin (n + 1)) K := diagonalMomentConstraint d (a none)
  let S := addressedActiveSet s.rows
  let p := deformedStationarityLine f G (a ∘ some) d S
  let q : MvPolynomial (Fin (n + 1)) K := negativePurePowers (2 * d * (1 + (n + 1)))
  have hM (j : Option (LiftedSignTest (Fin m))) :
      D.mvCoeffDegree (diagonalMomentConstraint (n := n + 1) d (a j)) = 0 :=
    diagonalMomentConstraint_baseDegree D d (a j) (D.degree_natCast _)
  have hF : D.polyCoefficients.mvCoeffDegree (map Polynomial.C f) ≤ B :=
    (D.mvCoeffDegree_map_le D.polyCoefficients Polynomial.C D.polyCoeffDegree_const_le _).trans
      ((hM none).le.trans (Nat.zero_le _))
  have hG (i : LiftedSignTest (Fin m)) :
      D.polyCoefficients.mvCoeffDegree (polynomialLine (G i) (diagonalMomentConstraint d (a (some
        i)))) ≤ B :=
    polynomialLine_baseDegree_le D _ _ (finiteLiftedSignTest_baseDegree_le D g B hg i)
      ((hM (some i)).le.trans (Nat.zero_le _))
  have hp : D.polyCoefficients.mvCoeffDegree p ≤ (n + 2) * (2 * B) :=
    (stationarityPolynomial_baseDegree_le D.polyCoefficients _ _ S B hF (fun i _ => hG i)).trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right (addressedActiveSet_card_le s.rows) 1))
  exact projectedGradient_baseDegree_le D p q (sampleEquationDegree n d) _ _ _ _ hp
    ((negativePurePowers_baseDegree D _).le.trans (Nat.zero_le _))

end PolynomialSystems
