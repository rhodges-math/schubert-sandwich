import SchubertSandwich.AlgebraicAlgorithms.Sampling.Moments.MomentProjectionBank

/-! # Integer coefficient contributions after projecting a two-level polynomial -/

namespace PolynomialSystems

open MvPolynomial

variable {n b base : ℕ}

/-- One term of the projected coefficient uses the moment direction and
the corresponding unchanged base-coordinate coefficient. -/
noncomputable def momentProjectionTerm (P : MvPolynomial (Option (Fin n)) (MvPolynomial (Fin b) ℤ))
    (direction degree : ℕ) (u : Fin b →₀ ℕ) (e : Option (Fin n) →₀ ℕ) : ℤ :=
  if e none = degree then
    ((P.coeff e).coeff u) * (direction : ℤ) ^ (∑ i : Fin n, i.val * e (some i))
  else 0

/-- Projecting the linear-form variables leaves a parallel sum of integer
coefficient products at each base exponent. -/
theorem momentProjection_coeff_sum (hb : 1 < base)
    (P : MvPolynomial (Option (Fin n)) (MvPolynomial (Fin b) ℤ)) (hp : P.totalDegree < base)
    (a j : ℕ) (u : Fin b →₀ ℕ) :
    ((projectToUnivariate (momentDirection a) P).coeff j).coeff u =
      ∑ i : Fin (base ^ (n + 1)),
        momentProjectionTerm P a j u ((linearExponentAddresses hb).symm i).val := by
  classical
  rw [coeff_projection_address_sum hb (momentDirection a) P hp, coeff_sum]
  apply Finset.sum_congr rfl
  intro i _
  let e := ((linearExponentAddresses hb).symm i).val
  change (if e none = j then P.coeff e * ∏ k, momentDirection a k ^ e (some k) else 0).coeff u = _
  by_cases he : e none = j
  · rw [momentProjectionTerm, ite_eq_left he, ite_eq_left he, momentDirection_prod]
    have hm : (a : MvPolynomial (Fin b) ℤ) = MvPolynomial.C (a : ℤ) :=
      (map_natCast MvPolynomial.C _).symm
    rw [hm, ← map_pow, mul_comm, coeff_C_mul, mul_comm]
  · rw [momentProjectionTerm, ite_eq_right he, ite_eq_right he, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply]

end PolynomialSystems
