import SchubertSandwich.PolynomialSystems.Elimination.AffineResultant

/-! # Bounds and explicit entry addresses for the resultant matrix -/

namespace PolynomialSystems

open MvPolynomial Matrix
open scoped Classical

variable {K : Type*} [CommRing K] {n : ℕ}

/-- Each truncated exponent vector is contained in a coordinate box of side `m + 1`. -/
theorem card_truncatedExponent_le (m : ℕ) :
    Fintype.card (TruncatedExponent (Fin n) m) ≤ (m + 1) ^ n := by
  let embed : TruncatedExponent (Fin n) m → BoundedExponent (fun _ : Fin n => m + 1) :=
    fun e => ⟨e.val, fun i => by
      apply Nat.lt_succ_of_le
      have h : e.val.sum (fun _ a => a) ≤ m := e.property
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
      exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h⟩
  have hinj : Function.Injective embed := fun _ _ h =>
    Subtype.ext (congrArg (fun e : BoundedExponent (fun _ : Fin n => m + 1) => e.val) h)
  have h := Fintype.card_le_of_injective embed hinj
  rwa [card_boundedExponent, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h

/-- An equation column reads a shifted input coefficient at an address that
dominates the shift. -/
theorem affineResultantMatrix_equation_entry (f : Fin n → MvPolynomial (Fin n) K) (d : ℕ)
    (u : Option (Fin n) → K) (r e : TruncatedExponent (Fin n) (affineResultantDegree n d))
    (h : (resultantExcessCoordinates e.val d).Nonempty) :
    let i := resultantPivot e.val d h
    let s := e.val - Finsupp.single i d
    affineResultantMatrix f d u r e = if s ≤ r.val then (f i).coeff (r.val - s) else 0 := by
  simp only [affineResultantMatrix, Matrix.of_apply, affineResultantColumn, dite_eq_left h,
    coeff_monomial_mul', one_mul]

/-- A linear-form column reads a shifted coefficient of the given linear form. -/
theorem affineResultantMatrix_linear_entry (f : Fin n → MvPolynomial (Fin n) K) (d : ℕ)
    (u : Option (Fin n) → K) (r e : TruncatedExponent (Fin n) (affineResultantDegree n d))
    (h : ¬ (resultantExcessCoordinates e.val d).Nonempty) :
    affineResultantMatrix f d u r e =
      if e.val ≤ r.val then (resultantLinear u).coeff (r.val - e.val) else 0 := by
  simp only [affineResultantMatrix, Matrix.of_apply, affineResultantColumn, dite_eq_right h,
    coeff_monomial_mul', one_mul]

end PolynomialSystems
