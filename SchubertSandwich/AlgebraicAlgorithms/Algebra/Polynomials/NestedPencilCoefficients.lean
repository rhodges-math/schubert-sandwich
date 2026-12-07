import SchubertSandwich.PolynomialSystems.Elimination.RawGradientResultant

/-! # Direct coefficients of the two-deformation gradient pencil -/

namespace PolynomialSystems

open MvPolynomial

variable {K : Type*} [CommRing K] {n : ℕ}

/-- The outer parameter selects the initial coefficient or the difference
of the endpoints. Higher coefficients vanish. -/
theorem polynomialLine_coeff (p q : MvPolynomial (Fin n) K) (e : Fin n →₀ ℕ) :
    (polynomialLine p q).coeff e =
      Polynomial.C (p.coeff e) + Polynomial.X * Polynomial.C (q.coeff e - p.coeff e) := by
  simp only [polynomialLine, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_sub,
    coeff_map, map_sub]

private theorem polynomialLine_coeff_zero (p q : MvPolynomial (Fin n) K) (e : Fin n →₀ ℕ) :
    ((polynomialLine p q).coeff e).coeff 0 = p.coeff e := by
  rw [polynomialLine_coeff, Polynomial.coeff_add, Polynomial.coeff_X_mul_zero,
    Polynomial.coeff_C_zero, add_zero]

private theorem polynomialLine_coeff_succ (p q : MvPolynomial (Fin n) K) (e : Fin n →₀ ℕ) (j : ℕ) :
    ((polynomialLine p q).coeff e).coeff (j + 1) = if j = 0 then q.coeff e - p.coeff e else 0 := by
  rw [polynomialLine_coeff, Polynomial.coeff_add, Polynomial.coeff_X_mul,
    Polynomial.coeff_C, Polynomial.coeff_C, ite_eq_right (Nat.succ_ne_zero _), zero_add]

/-- An equation column reads one shifted spatial exponent, scaled by the
incremented exponent digit and the selected deformation coefficient. -/
theorem gradientPencil_nested_coeff (p : MvPolynomial (Fin n) (Polynomial K))
    (q : MvPolynomial (Fin n) K) (i : Fin n) (e : Fin n →₀ ℕ) (outer inner : ℕ) :
    let f := e + Finsupp.single i 1
    ((((gradientPencil p q i).coeff e).coeff outer).coeff inner) =
      (match outer with
      | 0 => (p.coeff f).coeff inner
      | 1 => ((if inner = 0 then q.coeff f else 0) - (p.coeff f).coeff inner)
      | _ + 2 => 0) * (e i + 1 : ℕ) := by
  intro f
  dsimp only [f]
  rw [gradientPencil, MvPolynomial.coeff_pderiv]
  rw [show ((e i : ℕ) : Polynomial (Polynomial K)) + 1 = ((e i + 1 : ℕ) : Polynomial
    (Polynomial K)) from
    (Nat.cast_succ _).symm]
  simp only [Polynomial.coeff_mul_natCast]
  cases outer with
  | zero => rw [polynomialLine_coeff_zero]
  | succ outer =>
    rw [polynomialLine_coeff_succ]
    cases outer with
    | zero => simp only [ite_true, Polynomial.coeff_sub, MvPolynomial.coeff_map, Polynomial.coeff_C]
    | succ outer => simp only [Nat.succ_ne_zero, ite_false, Polynomial.coeff_zero]

end PolynomialSystems
