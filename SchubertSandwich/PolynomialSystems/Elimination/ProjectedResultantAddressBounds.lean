import SchubertSandwich.PolynomialSystems.Elimination.ParameterDegreeDeterminant
import SchubertSandwich.PolynomialSystems.Elimination.ResultantMatrixAddresses

/-! # Address bounds for the coefficients read from a resultant pencil -/

namespace PolynomialSystems

open MvPolynomial

variable {K : Type*} [CommRing K] {n : ℕ}

private theorem parameterDegrees_natCast (k : ℕ) :
    ParameterDegreesLE (k : Polynomial (Polynomial K)) 0 0 := by
  rw [← map_natCast Polynomial.C]
  exact (ParameterDegreesLE.constant _).mono le_rfl (Polynomial.natDegree_natCast _).le

/-- In a gradient pencil, the outer parameter is affine and the inner
parameter degree is inherited from the original coefficients. -/
theorem gradientPencil_parameterDegrees (P : MvPolynomial (Fin n) (Polynomial K))
    (q : MvPolynomial (Fin n) K) (i : Fin n) {B : ℕ}
    (hP : ∀ e, (P.coeff e).natDegree ≤ B) :
    CoeffParameterDegreesLE (gradientPencil P q i) 1 B := by
  have hMapP : CoeffParameterDegreesLE (map Polynomial.C P) 0 B := by
    intro e
    rw [coeff_map]
    exact (ParameterDegreesLE.constant _).mono le_rfl (hP e)
  have hMapQ : CoeffParameterDegreesLE (map Polynomial.C (map Polynomial.C q)) 0 B := by
    intro e
    rw [coeff_map, coeff_map]
    exact (ParameterDegreesLE.constant _).mono le_rfl ((Polynomial.natDegree_C _).le.trans
      (Nat.zero_le _))
  have hMul : CoeffParameterDegreesLE
      (C Polynomial.X * (map Polynomial.C (map Polynomial.C q) - map Polynomial.C P)) 1 B := by
    simpa only [Nat.add_zero, Nat.zero_add] using
      (CoeffParameterDegreesLE.constant _ ParameterDegreesLE.X).mul (hMapQ.sub hMapP)
  have hLine := (hMapP.mono (Nat.zero_le _) le_rfl).add hMul
  intro e
  rw [gradientPencil, coeff_pderiv]
  change ParameterDegreesLE ((polynomialLine P (map Polynomial.C q)).coeff
    (e + Finsupp.single i 1) * ((↑(e i) : Polynomial (Polynomial K)) + 1)) 1 B
  have hm := (hLine (e + Finsupp.single i 1)).mul
    ((parameterDegrees_natCast (K := K) (e i)).add ParameterDegreesLE.one)
  simpa only [polynomialLine, Nat.add_zero, Nat.zero_add] using hm

private theorem coeff_resultantLinear_parameterDegrees
    (u : Option (Fin n) → MvPolynomial (Option (Fin n)) (Polynomial (Polynomial K)))
    (a b : ℕ) (hu : ∀ i, CoeffParameterDegreesLE (u i) a b) (e : Fin n →₀ ℕ) :
    CoeffParameterDegreesLE ((resultantLinear u).coeff e) a b := by
  classical
  have zeroAux : CoeffParameterDegreesLE (0 : MvPolynomial (Option (Fin n)) (Polynomial
    (Polynomial K))) a b :=
    fun _ => ParameterDegreesLE.zero _ _
  rw [coeff_resultantLinear]
  apply CoeffParameterDegreesLE.add
  · split
    · exact hu none
    · exact zeroAux
  · apply CoeffParameterDegreesLE.sum
    intro i _
    split
    · exact hu (some i)
    · exact zeroAux

/-- The coordinate exponent box bounds the number of rows in the resultant determinant. -/
abbrev resultantMatrixBound (n d : ℕ) : ℕ := (affineResultantDegree n d + 1) ^ n

/-- The determinant has degree at most its order in the outer parameter and
at most its order times the input cap in the inner parameter. -/
theorem resultant_gradientParameterDegrees
    (P : MvPolynomial (Fin n) (Polynomial K)) (q : MvPolynomial (Fin n) K)
    (d : ℕ) {B : ℕ} (hP : ∀ e, (P.coeff e).natDegree ≤ B) :
    CoeffParameterDegreesLE (symbolicResultant (gradientPencil P q) d)
      (resultantMatrixBound n d) (resultantMatrixBound n d * B) := by
  classical
  unfold symbolicResultant affineResultant
  have h := CoeffParameterDegreesLE.det
    (affineResultantMatrix (fun i => map C (gradientPencil P q i)) d X)
    (a := 1) (b := B) (fun row col => ?_)
  · have hOrder := card_truncatedExponent_le (n := n) (affineResultantDegree n d)
    exact h.mono (by rw [Nat.mul_one]; exact hOrder) (Nat.mul_le_mul_right _ hOrder)
  rw [affineResultantMatrix, Matrix.of_apply, affineResultantColumn]
  split
  · rw [coeff_monomial_mul']
    split
    · rw [one_mul, coeff_map]
      exact CoeffParameterDegreesLE.constant _ (gradientPencil_parameterDegrees _ _ _ hP _)
    · simpa only [map_zero] using CoeffParameterDegreesLE.constant (σ := Option (Fin n))
        0 (ParameterDegreesLE.zero (K := K) 1 B)
  · rw [coeff_monomial_mul']
    split
    swap
    · simpa only [map_zero] using CoeffParameterDegreesLE.constant (σ := Option (Fin n))
        0 (ParameterDegreesLE.zero (K := K) 1 B)
    rw [one_mul]
    exact coeff_resultantLinear_parameterDegrees X 1 B (fun i =>
      (CoeffParameterDegreesLE.coord i).mono (Nat.zero_le _) (Nat.zero_le _)) _

/-- Every nonzero projected readout lies within the bounded coefficient box. -/
theorem projectedGradientCoefficient_address_le
    (P : MvPolynomial (Fin (n + 1)) (Polynomial K)) (q : MvPolynomial (Fin (n + 1)) K)
    (d k j ell : ℕ) {B : ℕ} (hP : ∀ e, (P.coeff e).natDegree ≤ B)
    (h : projectedGradientCoefficient P q d k j ell ≠ 0) :
    k ≤ resultantMatrixBound (n + 1) d ∧
      j ≤ resultantMatrixBound (n + 1) d * B ∧ ell ≤ d ^ (n + 1) := by
  classical
  let R := symbolicResultant (gradientPencil P q) d
  let T := nestedCoefficient R k j
  have hT : T ≠ 0 := by
    intro he
    apply h
    change dropLiftCoefficient T ell = 0
    rw [he, dropLiftCoefficient, map_zero, map_zero, Polynomial.coeff_zero]
  obtain ⟨e, he⟩ := support_nonempty.mpr hT
  have hkj := (resultant_gradientParameterDegrees P q d hP e).index_le_of_coeff_ne_zero
    (by exact (coeff_nestedCoefficient R k j e) ▸ mem_support_iff.mp he)
  let V := rename (dropLiftCoordinateEquiv n) T
  have hEll : ell ≤ (optionEquivLeft K (Option (Fin n)) V).natDegree :=
    Polynomial.le_natDegree_of_ne_zero h
  rw [natDegree_optionEquivLeft] at hEll
  have hV : V.totalDegree ≤ T.totalDegree := totalDegree_rename_le _ _
  have hTR : T.totalDegree ≤ R.totalDegree := Finset.sup_mono (support_nestedCoefficient_subset R
    k j)
  have hR : R.totalDegree ≤ d ^ (n + 1) := (symbolicResultant_degree (gradientPencil P q)
    d).totalDegree_le
  have hSize := (degreeOf_le_totalDegree V none).trans (hV.trans (hTR.trans hR))
  exact ⟨hkj.1, hkj.2, hEll.trans hSize⟩

end PolynomialSystems
