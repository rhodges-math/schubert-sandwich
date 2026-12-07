import SchubertSandwich.AlgebraicAlgorithms.Renegar.Coefficients.CoefficientImportRadix
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Layout.DenseExponentFrame

/-! # Exact coefficient readdressing from the input radix -/

namespace PolynomialSystems

variable {n : ℕ}

/-- An active slot is a genuine destination address whose digits fit the input degree cap. -/
def renegarInitSlotActive (n degree radix address : ℕ) : Prop :=
  address < radix ^ n ∧ exponentAddressDegree n radix address ≤ degree

/-- Decide whether the initial radix address indexes a stored coefficient. -/
instance (n degree radix address : ℕ) : Decidable (renegarInitSlotActive n degree radix address) :=
  inferInstanceAs (Decidable (_ < _ ∧ _ ≤ degree))

private theorem initialDigit_le {degree radix address : ℕ}
    (degreeBound : exponentAddressDegree n radix address ≤ degree) (i : Fin n) :
    exponentAtAddress radix address i ≤ degree :=
  truncatedExponent_coordinate_le (truncatedExponentAtAddress address degreeBound) i

/-- Every active destination coefficient has a slot in the source radix,
including the degree-zero radix with its single constant coefficient. -/
theorem renegarInitRadixAddress_lt {degree radix address : ℕ}
    (h : renegarInitSlotActive n degree radix address) :
    radixExponent (degree + 1) (exponentAtAddress (n := n) radix address) < (degree + 1) ^ n := by
  by_cases positive : 0 < degree
  · apply radixExponent_lt (by omega)
    exact fun i => Nat.lt_succ_of_le (initialDigit_le h.2 i)
  · have zero : degree = 0 := by omega
    have digits : exponentAtAddress (n := n) radix address = 0 := by
      ext i
      exact Nat.le_zero.mp (zero ▸ initialDigit_le h.2 i)
    rw [digits, zero]
    simp [radixExponent_eq_sum]

private theorem coeff_inputRadix (p : MvPolynomial (Fin n) ℤ) (degree : ℕ)
    (pDegree : p.totalDegree ≤ degree) (e : Fin n →₀ ℕ) (digits : ∀ i, e i ≤ degree) :
    (radixPolynomial (degree + 1) p).coeff (radixExponent (degree + 1) e) = p.coeff e := by
  by_cases positive : 0 < degree
  · exact coeff_radixPolynomial _ (by omega) p (Nat.lt_succ_of_le pDegree) e
      (fun i => Nat.lt_succ_of_le (digits i))
  · have zero : degree = 0 := by omega
    subst degree
    have eZero : e = 0 := by
      ext i
      exact Nat.le_zero.mp (digits i)
    have constant := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp pDegree)
    rw [eZero, show radixExponent (0 + 1) (0 : Fin n →₀ ℕ) = 0 by simp [radixExponent_eq_sum]]
    conv_lhs => rw [constant]
    rw [radixPolynomial, MvPolynomial.eval₂Hom_C, Polynomial.coeff_C_zero]

/-- Readdressing an active coefficient reads the same integer. Every other
address of the destination polynomial has coefficient zero. -/
theorem renegarInitRadix_coeff (p : MvPolynomial (Fin n) ℤ) {degree radix address : ℕ}
    (pDegree : p.totalDegree ≤ degree) (radixTwo : 1 < radix) (radixLarge : degree < radix) :
    (radixPolynomial radix p).coeff address =
      if renegarInitSlotActive n degree radix address then
        (radixPolynomial (degree + 1) p).coeff
          (radixExponent (degree + 1) (exponentAtAddress (n := n) radix address))
      else 0 := by
  have pBound := pDegree.trans_lt radixLarge
  by_cases within : address < radix ^ n
  · let index : Fin (radix ^ n) := ⟨address, within⟩
    let e : Fin n →₀ ℕ := exponentAtAddress radix address
    have hAddress : radixExponent radix e = address :=
      radixExponent_exponentAtAddress radixTwo index
    have coeff : (radixPolynomial radix p).coeff address = p.coeff e := by
      rw [← hAddress]
      exact coeff_radixPolynomial radix radixTwo p pBound e
        (fun i => exponentAtAddress_lt (by omega) address i)
    rw [coeff]
    by_cases active : renegarInitSlotActive n degree radix address
    · rw [ite_eq_left active]
      exact (coeff_inputRadix p degree pDegree e (fun i => initialDigit_le active.2 i)).symm
    · rw [ite_eq_right active]
      apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
      change p.totalDegree < e.sum (fun _ exp => exp)
      have degreeOut : degree < exponentAddressDegree n radix address :=
        Nat.lt_of_not_ge (fun cap => active ⟨within, cap⟩)
      rw [← exponentAddressDegree_eq]
      exact pDegree.trans_lt degreeOut
  · rw [ite_eq_right (fun active => within active.1)]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      ((natDegree_radixPolynomial_lt radix radixTwo p pBound).trans_le (Nat.le_of_not_gt within))

end PolynomialSystems
