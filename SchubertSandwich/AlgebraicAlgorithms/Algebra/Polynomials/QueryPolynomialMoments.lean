import SchubertSandwich.AlgebraicAlgorithms.Algebra.Arithmetic.DeterminantTarskiQuery
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.CompressedSignTable

/-! # The entries of a compressed sign system are determinant queries -/

namespace PolynomialSystems

open Polynomial Matrix

variable {ι : Type*} [Fintype ι]

private theorem signedInteger_sign_mul (x y : ℝ) :
    signedInteger (SignType.sign (x * y)) = signedInteger (SignType.sign x) * signedInteger
      (SignType.sign y) := by
  rw [sign_mul]
  cases SignType.sign x <;> cases SignType.sign y <;> decide

private theorem signedInteger_sign_pow (x : ℝ) (k : ℕ) :
    signedInteger (SignType.sign (x ^ k)) = signedInteger (SignType.sign x) ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, sign_pos zero_lt_one]; decide
  | succ k ih => rw [pow_succ, pow_succ, signedInteger_sign_mul, ih]

private theorem signedInteger_sign_prod {α : Type*} (s : Finset α) (f : α → ℝ) :
    signedInteger (SignType.sign (∏ i ∈ s, f i)) = ∏ i ∈ s, signedInteger (SignType.sign
      (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, sign_pos zero_lt_one]; decide
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, signedInteger_sign_mul,
    ih]

/-- A query multiplies the selected polynomials with exponents in `{0,1,2}`. -/
noncomputable def queryPolynomial {K : Type*} [CommSemiring K]
    (g : ι → Polynomial K) (e : ι → Fin 3) : Polynomial K :=
  ∏ i, (g i) ^ (e i).val

/-- Polynomial arithmetic above an algebraic sample preserves the exact sign moments. -/
theorem determinantRealQuery_eq_signMoment (p : Polynomial ℝ) (hp : p ≠ 0)
    (g : ι → Polynomial ℝ) (e : ι → Fin 3) :
    determinantRealQuery p (queryPolynomial g e) =
      signMoment p.roots.toFinset (fun x i => SignType.sign ((g i).eval x)) e := by
  classical
  rw [determinantRealQuery_eq_rootSum hp, signMoment]
  apply Finset.sum_congr rfl
  intro x _
  change signedInteger (SignType.sign (evalRingHom x (queryPolynomial g e))) = _
  rw [queryPolynomial, map_prod, signedInteger_sign_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_pow, signedInteger_sign_pow]
  rfl

end PolynomialSystems
