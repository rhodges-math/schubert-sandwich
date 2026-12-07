import SchubertSandwich.PolynomialSystems.Elimination.SamplingResultantMagnitude
import SchubertSandwich.PolynomialSystems.Elimination.SamplingDegreeBounds

/-! # Magnitude bounds for the projected parameter and Taylor charts -/

namespace PolynomialSystems

open MvPolynomial Polynomial
variable {K : Type*} [CommRing K] {m n d : ℕ}

private theorem projectToUnivariate_weight_le (D : MagnitudeMeasure K)
    (p : MvPolynomial (Option (Fin n)) K) (a A E : ℕ) (ha : a ≤ A) (hA : 1 ≤ A)
    (hE : p.totalDegree ≤ E) :
    D.polyCoefficients.weight (projectToUnivariate (momentDirection a) p) ≤
      (D.mvCoefficients _).weight p * (A ^ n) ^ E := by
  let W := D.polyCoefficients
  have hP : 1 ≤ A ^ n := Nat.one_le_of_lt (Nat.pow_pos (lt_of_lt_of_le Nat.zero_lt_one hA))
  let x : Option (Fin n) → Polynomial K := projectiveLift Polynomial.X (fun j => Polynomial.C
    (momentDirection a j))
  have hx (i : Option (Fin n)) : W.weight (x i) ≤ A ^ n := by
    cases i with
    | none =>
      change W.weight Polynomial.X ≤ _
      rw [D.polyWeight_X]
      exact hP
    | some j =>
      change W.weight (Polynomial.C ((a : K) ^ j.val)) ≤ _
      rw [D.polyWeight_C]
      exact (D.weight_pow_le _ _).trans (Nat.pow_le_pow_left ((D.weight_natCast_le _).trans ha) _
        |>.trans
        (Nat.pow_le_pow_right (lt_of_lt_of_le Nat.zero_lt_one hA) j.isLt.le))
  have h := D.weight_eval₂_le W Polynomial.C x p (A ^ n) (fun r => (D.polyWeight_C r).le) hP hx
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.zero_lt_of_lt
    (Nat.succ_le_iff.mp hP)) hE))

/-- This bounds the weight contributed by the moment-curve direction. -/
abbrev samplingDirectionWeight (n d : ℕ) : ℕ :=
  ((n * sampleFactorBound n d ^ 2 + 1) ^ n) ^ sampleFactorBound n d

/-- Substitution of the moment direction bounds the weight of the parameter polynomial. -/
theorem sampleParameterPolynomial_weight_le (D : MagnitudeMeasure K) (g : Fin m → MvPolynomial
  (Fin n) K)
    (s : SamplingShape m n d) (B : ℕ) (hB : (D.mvCoefficients (Option (Fin n))).weight
      (sampleResultantCoefficient g s) ≤ B) :
    D.polyCoefficients.weight (sampleParameterPolynomial g s) ≤ B * samplingDirectionWeight n d :=
  (projectToUnivariate_weight_le D _ s.direction.val _ _ s.direction.isLt.le
    (Nat.succ_le_succ (Nat.zero_le _)) (sampleResultantCoefficient_degree_le g s)).trans
      (Nat.mul_le_mul_right _ hB)

/-- The chart weight allows for the Taylor coefficient and the direction. -/
abbrev samplingCoordinateWeight (n d B : ℕ) : ℕ :=
  1 + (sampleFactorBound n d + 1) * (2 ^ sampleFactorBound n d * (B * samplingDirectionWeight n d))

/-- Each chart coordinate satisfies the same weight bound. -/
theorem sampleChartCoordinates_weight_le (D : MagnitudeMeasure K) (g : Fin m → MvPolynomial (Fin
  n) K)
    (s : SamplingShape m n d) (B : ℕ) (hB : (D.mvCoefficients (Option (Fin n))).weight
      (sampleResultantCoefficient g s) ≤ B)
    (i : Option (Fin n)) :
    D.polyCoefficients.weight (sampleChartCoordinates g s i) ≤ samplingCoordinateWeight n d B := by
  let W := D.polyCoefficients
  let F := sampleFactorBound n d
  let A := samplingDirectionWeight n d
  have hTail : (F + 1) * (2 ^ F * (B * A)) ≤ samplingCoordinateWeight n d B := Nat.le_add_left _ _
  cases i with
  | none =>
    let P := sampleParameterPolynomial g s
    let j := s.chartOrder.val + 1
    change W.weight (Polynomial.C (j : K) * Polynomial.hasseDeriv j P) ≤ _
    apply (W.weight_mul _ _).trans
    apply (Nat.mul_le_mul ((D.polyWeight_C _).le.trans ((D.weight_natCast_le _).trans
      (by exact Nat.add_le_add_right s.chartOrder.isLt.le 1))) ?_).trans hTail
    exact (D.polyWeight_hasseDeriv_le _ _).trans (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) (sampleParameterPolynomial_degree_le g s))
      (sampleParameterPolynomial_weight_le D g s B hB))
  | some j =>
    let R := sampleResultantCoefficient g s
    let p := pderiv (some j) R
    let P := projectToUnivariate (momentDirection s.direction.val) p
    change W.weight (Polynomial.hasseDeriv s.chartOrder.val P) ≤ _
    have hd : p.totalDegree ≤ F := ((pderiv_totalDegree_lt _ _).trans (Nat.sub_le _ _)).trans
      (sampleResultantCoefficient_degree_le g s)
    have hPw : W.weight P ≤ (F * B) * A :=
      (projectToUnivariate_weight_le D p _ _ _ s.direction.isLt.le
        (Nat.succ_le_succ (Nat.zero_le _)) hd).trans (Nat.mul_le_mul_right _
          ((D.mvWeight_pderiv_le R (some j)).trans (Nat.mul_le_mul
            (sampleResultantCoefficient_degree_le g s) hB)))
    have hPd : P.natDegree ≤ F := by
      let u := projectiveLift (Polynomial.X : Polynomial K) (fun i : Fin n =>
        Polynomial.C (momentDirection s.direction.val i : K))
      have hu (i : Option (Fin n)) : (u i).natDegree ≤ 1 := by
        cases i with
        | none => exact Polynomial.natDegree_X_le
        | some i => simp [u]
      have h := natDegree_substitute_le p hd u hu
      change (aeval u p).natDegree ≤ F
      simpa only [Nat.mul_one, Nat.one_mul] using h
    apply (D.polyWeight_hasseDeriv_le _ _).trans
    apply (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hPd) hPw).trans
    rw [Nat.mul_assoc F B A, Nat.mul_left_comm (2 ^ F)]
    exact (Nat.mul_le_mul_right _ (Nat.le_succ F)).trans hTail

end PolynomialSystems
