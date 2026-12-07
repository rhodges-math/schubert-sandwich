import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.FlattenResultant
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Radix.Shift

/-! # Read nested resultant coefficients by their flat radix indices -/

namespace PolynomialSystems

private theorem radixExponent_as_sum {n : ℕ} (base : ℕ) (e : Fin n →₀ ℕ) :
    radixExponent base e = ∑ i, e i * base ^ i.val := by
  rw [radixExponent_eq_sum]
  exact Finsupp.sum_fintype e (fun i k => k * base ^ i.val) (fun _ => Nat.zero_mul _)

/-- The leading coordinate is the least significant radix digit. -/
theorem radixExponent_cons {n : ℕ} (base d : ℕ) (e : Fin n →₀ ℕ) :
    radixExponent base (e.cons d) = d + base * radixExponent base e := by
  rw [radixExponent_as_sum, radixExponent_as_sum, Fin.sum_univ_succ]
  simp only [Finsupp.cons_zero, Finsupp.cons_succ, Fin.val_zero, pow_zero, Nat.mul_one]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.val_succ, pow_succ']
  ac_rfl

private theorem resultantOrder_left {n b : ℕ} (j : Fin (n + 1)) :
    resultantVariableOrder n b (.inl ((liftCoordinateEquiv n).symm j)) = j.castAdd (b + 2) := by
  simp [resultantVariableOrder]

private theorem resultantOrder_right {n b : ℕ} (j : Fin (b + 2)) :
    resultantVariableOrder n b (.inr j) = j.natAdd (n + 1) := by
  simp [resultantVariableOrder]

/-- The nested readouts use two low parameter digits after the linear-form prefix. -/
theorem resultantFlatExponent_address {n b : ℕ} (base outer inner : ℕ)
    (x : Option (Fin n) →₀ ℕ) (e : Fin b →₀ ℕ) :
    radixExponent base (resultantFlatExponent x outer inner e) =
      (∑ j : Fin (n + 1), x ((liftCoordinateEquiv n).symm j) * base ^ j.val) +
        base ^ (n + 1) * (outer + base * (inner + base * radixExponent base e)) := by
  let w := (e.cons inner).cons outer
  let E := resultantFlatExponent x outer inner e
  have hLeft (j : Fin (n + 1)) : E (j.castAdd (b + 2)) = x ((liftCoordinateEquiv n).symm j) := by
    rw [← resultantOrder_left, show E = resultantFlatExponent x outer inner e from rfl]
    unfold resultantFlatExponent
    rw [Finsupp.mapDomain_apply_of_injective (resultantVariableOrder n b).injective]
    exact Finsupp.sumFinsuppAddEquivProdFinsupp_symm_inl _ _
  have hRight (j : Fin (b + 2)) : E (j.natAdd (n + 1)) = w j := by
    rw [← resultantOrder_right, show E = resultantFlatExponent x outer inner e from rfl]
    unfold resultantFlatExponent
    rw [Finsupp.mapDomain_apply_of_injective (resultantVariableOrder n b).injective]
    exact Finsupp.sumFinsuppAddEquivProdFinsupp_symm_inr _ _
  change radixExponent base E = _
  rw [radixExponent_as_sum, Fin.sum_univ_add]
  simp only [hLeft, hRight, Fin.val_castAdd, Fin.val_natAdd]
  congr 1
  have hW : radixExponent base w = outer + base * (inner + base * radixExponent base e) := by
    dsimp only [w]
    rw [radixExponent_cons, radixExponent_cons]
  rw [← hW, radixExponent_as_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_add]
  ac_rfl

end PolynomialSystems
