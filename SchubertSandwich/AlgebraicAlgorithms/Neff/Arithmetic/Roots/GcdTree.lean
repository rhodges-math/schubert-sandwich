import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.DeterminantGcdInitial

/-! # Balanced exact common factors for derivative-prefix layers -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial

variable {K : Type*} [Field K] [DecidableEq K]

/-- Each level combines neighboring blocks by the normalized determinant GCD. -/
noncomputable def polynomialGcdTree (values : ℕ → K[X]) : ℕ → ℕ → K[X]
  | 0, b => values b
  | r + 1, b => determinantPolynomialGcdInitial (polynomialGcdTree values r (2 * b))
      (polynomialGcdTree values r (2 * b + 1))

/-- A normalized determinant GCD has exactly the common divisors over any
extension field. -/
theorem dvd_map_determinantPolynomialGcdInitial {L : Type*} [Field L] [DecidableEq L]
    (f : K →+* L) (p q : K[X]) (d : L[X]) :
    d ∣ (determinantPolynomialGcdInitial p q).map f ↔ d ∣ p.map f ∧ d ∣ q.map f := by
  rw [determinantPolynomialGcdInitial_eq, normalize_euclideanGcd_map, dvd_normalize_iff]
  constructor
  · exact fun h => ⟨h.trans (EuclideanDomain.gcd_dvd_left _ _), h.trans
    (EuclideanDomain.gcd_dvd_right _ _)⟩
  · exact fun h => EuclideanDomain.dvd_gcd h.1 h.2

/-- Divisibility of a block result by any field-extension polynomial is
equivalent to divisibility of every leaf in its interval. -/
theorem dvd_map_polynomialGcdTree {L : Type*} [Field L] [DecidableEq L]
    (f : K →+* L) (values : ℕ → K[X]) (d : L[X]) (r b : ℕ) :
    d ∣ (polynomialGcdTree values r b).map f ↔
      ∀ j < 2 ^ r, d ∣ (values (b * 2 ^ r + j)).map f := by
  induction r generalizing b with
  | zero =>
    simp only [polynomialGcdTree, pow_zero, Nat.mul_one]
    constructor
    · intro h j hj
      have hh : j = 0 := by omega
      simpa only [hh, Nat.add_zero] using h
    · intro h
      simpa only [Nat.add_zero] using h 0 (by decide)
  | succ r ih =>
    let n := 2 ^ r
    have hb : b * 2 ^ (r + 1) = 2 * b * n := by rw [pow_succ]; dsimp [n]; ring
    have hR : (2 * b + 1) * 2 ^ r = 2 * b * n + n := by dsimp [n]; ring
    rw [polynomialGcdTree, dvd_map_determinantPolynomialGcdInitial, ih, ih, hb, hR, pow_succ,
      Nat.mul_two]
    change (∀ j < n, d ∣ (values (2 * b * n + j)).map f) ∧
      (∀ j < n, d ∣ (values (2 * b * n + n + j)).map f) ↔
      ∀ j < n + n, d ∣ (values (2 * b * n + j)).map f
    constructor
    · rintro ⟨h₁, h₂⟩ j hj
      by_cases h : j < n
      · exact h₁ j h
      · have he : 2 * b * n + n + (j - n) = 2 * b * n + j := by omega
        rw [← he]
        exact h₂ (j - n) (by omega)
    · intro h
      refine ⟨fun j hj => h j (by omega), fun j hj => ?_⟩
      simpa only [Nat.add_assoc] using h (n + j) (by omega)

/-- The output of every nonempty block divides the fixed polynomial when
each leaf divides it. -/
theorem polynomialGcdTree_dvd (values : ℕ → K[X]) {p : K[X]}
    (h : ∀ j, values j ∣ p) (r b : ℕ) : polynomialGcdTree values r b ∣ p := by
  induction r generalizing b with
  | zero => exact h b
  | succ r ih =>
    rw [polynomialGcdTree, determinantPolynomialGcdInitial_eq, normalize_dvd_iff]
    exact (EuclideanDomain.gcd_dvd_left _ _).trans (ih (2 * b))

end PolynomialSystems
