
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.SquarefreePart
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.GeneralSturmMask
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Poly.QuotientMatrix

/-! # Determinant preprocessing for a square-free input -/

namespace PolynomialSystems

open Polynomial Finset
open scoped Polynomial BigOperators

variable {K : Type*} [Field K] [DecidableEq K]

/-- Reassemble the quotient from the coefficient vector given by Cramer's rule. -/
noncomputable def determinantPolynomialQuotient (p q : K[X]) : K[X] :=
  let A := polynomialQuotientMatrix q (polynomialQuotientWidth p q)
  let b := fun i : Fin (polynomialQuotientWidth p q) => p.coeff (q.natDegree + i.val)
  ∑ j : Fin (polynomialQuotientWidth p q), monomial j.val ((A.det⁻¹ • A.cramer b) j)

omit [DecidableEq K] in
/-- For a valid quotient degree the recovered polynomial is the ordinary quotient. -/
theorem determinantPolynomialQuotient_eq {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (hdeg : q.natDegree ≤ p.natDegree) :
    determinantPolynomialQuotient p q = p / q := by
  dsimp only [determinantPolynomialQuotient]
  rw [polynomialQuotientMatrix_cramer hp hq hdeg]
  have hn := polynomialQuotient_natDegree hp hq hdeg
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => monomial j ((p / q).coeff j))]
  exact ((p / q).as_sum_range' _ (by rw [hn]; exact Nat.lt_succ_self _)).symm


/-- The remainder from the same triangular coefficient computation, with
the zero and small-dividend branches taken directly. -/
noncomputable def determinantPolynomialRemainder (p q : K[X]) : K[X] :=
  if p = 0 then 0 else
    if q = 0 ∨ p.natDegree < q.natDegree then p else
      p - determinantPolynomialQuotient p q * q

/-- The determinant remainder agrees with Euclidean remainder for all inputs. -/
theorem determinantPolynomialRemainder_eq (p q : K[X]) :
    determinantPolynomialRemainder p q = p % q := by
  unfold determinantPolynomialRemainder
  split_ifs with hp h
  · subst p
    simp
  · rcases h with rfl | h
    · simp
    · have hqn : q ≠ 0 := fun he => by simp [he] at h
      symm
      apply (mod_eq_self_iff hqn).mpr
      rw [degree_eq_natDegree hp, degree_eq_natDegree hqn]
      exact_mod_cast h
  · rw [determinantPolynomialQuotient_eq hp (fun hq => h (Or.inl hq))
      (le_of_not_gt (fun hd => h (Or.inr hd))), mul_comm, ← EuclideanDomain.mod_eq_sub_mul_div]

/-- Compute the common factor with the derivative and divide by a second
family of coefficient determinants. -/
noncomputable def determinantSquarefreePart (p : K[X]) : K[X] :=
  determinantPolynomialQuotient p (determinantPolynomialGcd p p.derivative)

/-- The determinant preprocessing implements the square-free quotient. -/
theorem determinantSquarefreePart_eq [CharZero K] {p : K[X]} (hp : p ≠ 0) :
    determinantSquarefreePart p = neffSquarefreePart p := by
  have hd : p.derivative = 0 ∨ p.derivative.natDegree < p.natDegree := by
    by_cases hz : p.natDegree = 0
    · exact Or.inl (derivative_eq_zero.mpr hz)
    · exact Or.inr (natDegree_derivative_lt hz)
  unfold determinantSquarefreePart
  rw [determinantPolynomialGcd_eq_normalize hp hd]
  let g := EuclideanDomain.gcd p p.derivative
  have hgp : g ∣ p := EuclideanDomain.gcd_dvd_left _ _
  have hgn : g ≠ 0 := fun he => hp (zero_dvd_iff.mp (he ▸ hgp))
  exact determinantPolynomialQuotient_eq hp (monic_normalize hgn).ne_zero
    (natDegree_le_of_dvd ((normalize_associated g).dvd.trans hgp) hp)

end PolynomialSystems
