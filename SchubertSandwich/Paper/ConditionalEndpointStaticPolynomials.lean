import SchubertSandwich.Paper.ConditionalEndpointDenseCoefficients

/-! # The static coefficient templates agree with their quadratic polynomials -/

noncomputable section

namespace Sandwich

open MvPolynomial PolynomialSystems

variable {v slot : ℕ}

local notation "term" => denseMonomial v 3 slot
private abbrev pwr (i : Fin v) : ℕ := 3 ^ i.val

/-- The maximum constraint has one constant and one linear coefficient. -/
theorem endpointMaximumWord_spec (fits : slot < 3 ^ v) (i : Fin v) (negative : Bool) :
    slabMaximumWord slot (pwr i) 0 negative = smallShiftWord
      ((X i - C (if negative then -1 else 1) : MvPolynomial (Fin v) ℤ).coeff term) 0 := by
  simp only [slabMaximumWord, coeff_sub, endpointDenseCoeff_C fits, endpointDenseCoeff_X fits]
  have positive : 0 < pwr i := by positivity
  cases negative <;> by_cases hz : slot = 0 <;> by_cases hi : slot = pwr i <;>
    simp_all

/-- The lower endpoint of a chart coordinate is zero or minus one, and its upper endpoint is one. -/
theorem endpointBoxWord_spec (fits : slot < 3 ^ v) (i : Fin v) (upper lowerNegative : Bool) :
    slabBoxWord slot (pwr i) 0 upper lowerNegative = smallShiftWord
      ((if upper then 1 - X i else X i - C (if lowerNegative then -1 else 0) :
        MvPolynomial (Fin v) ℤ).coeff term) 0 := by
  have positive : 0 < pwr i := by positivity
  cases upper <;> cases lowerNegative <;>
    simp only [slabBoxWord, Bool.false_eq_true, ite_false, ite_true, Bool.false_or,
      Bool.true_or, coeff_sub, endpointDenseCoeff_C fits, endpointDenseCoeff_X fits,
      endpointDenseCoeff_one fits]
  all_goals by_cases hz : slot = 0 <;> by_cases hi : slot = pwr i <;> simp_all

/-- Off-pivot rows compare an output to the midpoint plus a slack product. -/
theorem endpointOffPivotWord_spec (fits : slot < 3 ^ v) (out mid half slack : Fin v) :
    endpointThreeTermsWord slot (pwr out) (pwr mid) (pwr half + pwr slack) 1 (-1) (-1) =
      smallShiftWord ((X out - (X mid + X half * X slack) : MvPolynomial (Fin v) ℤ).coeff term)
        0 := by
  simp only [endpointThreeTermsWord, coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    endpointDenseCoeff_X fits, endpointDenseCoeff_X_mul fits]
  split_ifs <;> rfl

/-- The free coordinate equation uses the pivot output and a tolerance times slack. -/
theorem endpointFreeOutputWord_spec (fits : slot < 3 ^ v) (out tol slack y : Fin v) :
    endpointThreeTermsWord slot (pwr out) (pwr tol + pwr slack) (pwr y) 1 1 (-1) =
      smallShiftWord ((X out + X tol * X slack - X y : MvPolynomial (Fin v) ℤ).coeff term) 0 := by
  simp only [endpointThreeTermsWord, coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    endpointDenseCoeff_X fits, endpointDenseCoeff_X_mul fits]
  split_ifs <;> rfl

/-- Either normal bound tests the difference of the two indicated squares. -/
theorem endpointBinSquaresWord_spec (fits : slot < 3 ^ v) (i j : Fin v) :
    endpointThreeTermsWord slot (pwr i + pwr i) (pwr j + pwr j) 0 1 (-1) 0 =
      smallShiftWord ((X i ^ 2 - X j ^ 2 : MvPolynomial (Fin v) ℤ).coeff term) 0 := by
  simp only [endpointThreeTermsWord, coeff_sub, endpointDenseCoeff_X_square fits, ite_self,
    add_zero]
  split_ifs <;> rfl

/-- The slack is bounded by comparing its square with one. -/
theorem endpointSlackWord_spec (fits : slot < 3 ^ v) (i : Fin v) :
    endpointThreeTermsWord slot 0 (pwr i + pwr i) 0 1 (-1) 0 =
      smallShiftWord ((1 - X i ^ 2 : MvPolynomial (Fin v) ℤ).coeff term) 0 := by
  simp only [endpointThreeTermsWord, coeff_sub, endpointDenseCoeff_one fits,
    endpointDenseCoeff_X_square fits, ite_self, add_zero]
  split_ifs <;> rfl

/-- Distinct square wires cannot name the same monomial slot. -/
private theorem squareSlot_ne {i j : Fin v} (different : i ≠ j) :
    pwr i + pwr i ≠ pwr j + pwr j := by
  intro same
  have powers : pwr i = pwr j := by omega
  exact different (Fin.ext ((Nat.pow_right_injective (by decide : 2 ≤ 3)) powers))

/-- The scaled tolerance square is read only on the full chart, and the derivative square always
has coefficient minus one. -/
theorem endpointDerivativeBoundWord_spec (fits : slot < 3 ^ v) (tol row : Fin v)
    (different : tol ≠ row) (d : ℕ) (full : Bool) :
    endpointDerivativeBoundWord slot (pwr tol) (pwr row) d full = smallShiftWord
      ((C (if full then (d : ℤ) else 0) * X tol ^ 2 - X row ^ 2 :
        MvPolynomial (Fin v) ℤ).coeff term) 0 := by
  have disjoint := squareSlot_ne different
  simp only [endpointDerivativeBoundWord, coeff_sub, endpointDenseCoeff_scaledSquare fits,
    endpointDenseCoeff_X_square fits, endpointMantissaWord_spec]
  cases full <;> by_cases hrow : slot = pwr row + pwr row <;>
    by_cases htol : slot = pwr tol + pwr tol <;> simp_all

private theorem linearSlot_ne_product (fits : slot < 3 ^ v) (i j k : Fin v)
    (linear : slot = pwr i) : slot ≠ pwr j + pwr k := by
  intro product
  have shapes := ((endpointDenseMonomial_linear fits i).2 linear).symm.trans
    ((endpointDenseMonomial_quadratic fits j k).2 product)
  have lengths := congrArg (fun f : Fin v →₀ ℕ => ∑ t : Fin v, f t) shapes
  simp [Finsupp.single_apply, Finset.sum_add_distrib] at lengths

/-- The linear row wire and the quadratic terms in the derivative link occupy different slots. -/
theorem endpointDerivativeLinkWord_spec {ι : Type*} {d : ℕ} (p : TargetRationalProgram ι)
    (name : TargetSlabWires (d := d) p → Fin v) (Dout : Fin d → ι → Fin p.size)
    (j : ι) (row : Fin v) (fits : slot < 3 ^ v) (normal derivative : ℕ → ℕ)
    (hn : ∀ i : Fin d, normal i.val = pwr (name (.inl (.inr (.inl i)))))
    (hd : ∀ i : Fin d, derivative i.val = pwr (name (.inr (Dout i j)))) :
    endpointDerivativeLinkWord slot (pwr row) (slabRowMultiplicity d slot normal derivative) =
      smallShiftWord ((X row - rename name (integralSlabRow p Dout j)).coeff term) 0 := by
  classical
  have count : (slabRowMultiplicity d slot normal derivative : ℤ) =
      ∑ i : Fin d, if slot = normal i.val + derivative i.val then 1 else 0 := by
    rw [slabRowMultiplicity, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter,
      Fin.sum_univ_eq_sum_range (fun i => if slot = normal i + derivative i then (1 : ℤ) else 0)]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp
  have hval := endpointDenseCoeff_row p name Dout j fits
  simp only [← hn, ← hd] at hval
  rw [← count] at hval
  rw [coeff_sub, endpointDenseCoeff_X fits, hval]
  unfold endpointDerivativeLinkWord
  by_cases hrow : slot = pwr row
  · have zero : (slabRowMultiplicity d slot normal derivative : ℤ) = 0 := by
      rw [count]
      apply Finset.sum_eq_zero
      intro i _
      rw [hn i, hd i, ite_eq_right (linearSlot_ne_product fits row _ _ hrow)]
    rw [zero, sub_zero]
    have address : slot = 3 ^ row.val := hrow
    rw [ite_eq_left hrow, ite_eq_left address]
  · simp [hrow, endpointMantissaWord_spec]

end Sandwich
