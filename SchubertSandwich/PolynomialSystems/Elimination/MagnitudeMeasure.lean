import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Int.Units

/-! # Integer magnitude bounds for polynomial arithmetic -/

namespace PolynomialSystems

/-- A nonnegative magnitude bounded by sums and products of magnitudes. -/
structure MagnitudeMeasure (R : Type*) [CommRing R] where
  /-- The magnitude bound assigned to each element. -/
  weight : R → ℕ
  weight_zero : weight 0 = 0
  weight_one : weight 1 = 1
  weight_add : ∀ a b, weight (a + b) ≤ weight a + weight b
  weight_mul : ∀ a b, weight (a * b) ≤ weight a * weight b
  weight_neg : ∀ a, weight (-a) = weight a

namespace MagnitudeMeasure

variable {R : Type*} [CommRing R] (D : MagnitudeMeasure R)

/-- The weight of a natural constant is bounded by that constant. -/
theorem weight_natCast_le (n : ℕ) : D.weight (n : R) ≤ n := by
  induction n with
  | zero => simp only [Nat.cast_zero, D.weight_zero, le_refl]
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (D.weight_add _ _).trans (by rw [D.weight_one]; exact Nat.add_le_add_right ih _)

/-- The weight of a difference is bounded by the sum of its operand weights. -/
theorem weight_sub_le (a b : R) : D.weight (a - b) ≤ D.weight a + D.weight b := by
  rw [sub_eq_add_neg]
  simpa only [D.weight_neg] using D.weight_add a (-b)

/-- The weight of a power is bounded by the same power of the weight. -/
theorem weight_pow_le (a : R) (n : ℕ) : D.weight (a ^ n) ≤ D.weight a ^ n := by
  induction n with
  | zero => simp only [pow_zero, D.weight_one, le_refl]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (D.weight_mul _ _).trans (Nat.mul_le_mul_right _ ih)

/-- The weight of a finite sum is at most the sum of the weights. -/
theorem weight_sum_le {ι : Type*} (s : Finset ι) (f : ι → R) :
    D.weight (∑ i ∈ s, f i) ≤ ∑ i ∈ s, D.weight (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, D.weight_zero, le_refl]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (D.weight_add _ _).trans (Nat.add_le_add_left ih _)

/-- The weight of a finite product is at most the product of the weights. -/
theorem weight_prod_le {ι : Type*} (s : Finset ι) (f : ι → R) :
    D.weight (∏ i ∈ s, f i) ≤ ∏ i ∈ s, D.weight (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, D.weight_one, le_refl]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (D.weight_mul _ _).trans (Nat.mul_le_mul_left _ ih)

/-- A factorial number of products bounds the determinant magnitude. -/
theorem weight_det_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) (B : ℕ) (hA : ∀ i j, D.weight (A i j) ≤ B) :
    D.weight A.det ≤ (Fintype.card ι).factorial * B ^ Fintype.card ι := by
  rw [Matrix.det_apply]
  apply (D.weight_sum_le _ _).trans
  have hTerm (π : Equiv.Perm ι) : D.weight ((π.sign : ℤ) • ∏ i, A (π i) i) ≤ B ^ Fintype.card ι :=
    by
    have hProd : D.weight (∏ i, A (π i) i) ≤ B ^ Fintype.card ι := by
      calc
        _ ≤ ∏ i, D.weight (A (π i) i) := D.weight_prod_le _ _
        _ ≤ ∏ _ : ι, B := Finset.prod_le_prod (fun i _ => hA (π i) i)
        _ = _ := by rw [Finset.prod_const, Finset.card_univ]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with he | he
    · rw [he, Units.val_one, one_zsmul]
      exact hProd
    · rw [he, Units.val_neg, Units.val_one, neg_one_zsmul, D.weight_neg]
      exact hProd
  calc
    _ ≤ ∑ _ : Equiv.Perm ι, B ^ Fintype.card ι := Finset.sum_le_sum (fun π _ => hTerm π)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul,
      Nat.cast_id]

end MagnitudeMeasure

/-- Integer magnitude is absolute value in natural-number form. -/
def intMagnitudeMeasure : MagnitudeMeasure ℤ where
  weight := Int.natAbs
  weight_zero := rfl
  weight_one := rfl
  weight_add := Int.natAbs_add_le
  weight_mul := fun _ _ => (Int.natAbs_mul _ _).le
  weight_neg := Int.natAbs_neg

end PolynomialSystems
