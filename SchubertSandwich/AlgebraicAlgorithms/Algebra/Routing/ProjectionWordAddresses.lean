import SchubertSandwich.AlgebraicAlgorithms.Algebra.Routing.ProjectedAddressArithmetic
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Moments.MomentProjectionModular
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Moments.MomentProjectionTerm
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Radix.MatrixWord

/-! # Bounds and equality of the flattened projection word addresses -/

namespace PolynomialSystems

/-- The inserted lift exponent stays within the radix when all input digits do. -/
theorem insertLiftExponent_digits {n base lift : ℕ} {e : Option (Fin n) →₀ ℕ}
    (hl : lift < base) (he : ∀ i, e i < base) :
    ∀ i, insertLiftExponent lift e i < base := by
  intro i
  obtain ⟨j, rfl⟩ := (dropLiftCoordinateEquiv n).symm.surjective i
  cases j with
  | none => exact (insertLiftExponent_extra lift e).trans_lt hl
  | some j => rw [insertLiftExponent_retained]; exact he j

/-- All digits of a flattened resultant exponent stay within the radix under the component
bounds. -/
theorem resultantFlatExponent_digits {n b base outer inner : ℕ}
    {x : Option (Fin n) →₀ ℕ} {e : Fin b →₀ ℕ}
    (hx : ∀ i, x i < base) (ho : outer < base) (hi : inner < base)
    (he : ∀ i, e i < base) :
    ∀ i, resultantFlatExponent x outer inner e i < base := by
  intro i
  obtain ⟨j, rfl⟩ := (resultantVariableOrder n b).surjective i
  unfold resultantFlatExponent
  rw [Finsupp.mapDomain_apply_of_injective (resultantVariableOrder n b).injective]
  cases j with
  | inl j =>
    rw [Finsupp.sumFinsuppAddEquivProdFinsupp_symm_inl]
    exact hx j
  | inr j =>
    rw [Finsupp.sumFinsuppAddEquivProdFinsupp_symm_inr]
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [Finsupp.cons_zero]
      exact ho
    · rw [Finsupp.cons_succ]
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [Finsupp.cons_zero]
        exact hi
      · rw [Finsupp.cons_succ]
        exact he i

/-- Re-encoding the exponents decoded from a linear address recovers that address. -/
theorem linearRadixWeight_symm {n base : ℕ} (hb : 1 < base) (t : Fin (base ^ (n + 1))) :
    linearRadixWeight base ((linearExponentAddresses hb).symm t).val = t.val := by
  have h := radixExponent_exponentAtAddress hb t
  rw [radixExponent_eq_sum] at h
  have hSum := Finsupp.sum_fintype (exponentAtAddress (n := n + 1) base t.val)
    (fun (i : Fin (n + 1)) k => k * base ^ i.val) (fun _ => Nat.zero_mul _)
  rw [hSum] at h
  refine (Finset.sum_congr rfl fun i _ => ?_).trans h
  rw [linearExponentAddresses_symm_apply, Equiv.apply_symm_apply]

/-- The head exponent is the lowest radix digit of a linear address. -/
theorem linearExponentAddresses_head {n base : ℕ} (hb : 1 < base) (t : Fin (base ^ (n + 1))) :
    ((linearExponentAddresses hb).symm t).val none = t.val % base := by
  rw [linearExponentAddresses_symm_apply, exponentAtAddress_apply]
  simp only [show liftCoordinateEquiv n none = 0 from rfl, Fin.val_zero, pow_zero, Nat.div_one]

end PolynomialSystems
