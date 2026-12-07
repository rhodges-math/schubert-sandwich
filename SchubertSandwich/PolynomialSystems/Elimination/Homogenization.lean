import SchubertSandwich.PolynomialSystems.Elimination.TruncatedMonomials
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # Homogenization on the affine chart and at infinity -/

namespace PolynomialSystems

open MvPolynomial

/-- Join an affine coordinate vector with the extra homogenizing coordinate. -/
def projectiveLift {σ R : Type*} (a : R) (x : σ → R) (i : Option σ) : R := i.elim a x

/-- The new coordinate is the specified denominator. -/
@[simp] theorem projectiveLift_none {σ R : Type*} (a : R) (x : σ → R) :
    projectiveLift a x none = a := rfl

/-- The original coordinates are unchanged by the lift. -/
@[simp] theorem projectiveLift_some {σ R : Type*} (a : R) (x : σ → R) (i : σ) :
    projectiveLift a x (some i) = x i := rfl

variable {σ R : Type*} [Fintype σ] [CommSemiring R]

private theorem truncatedExponent_degree_le {d : ℕ} (e : TruncatedExponent σ d) :
    e.val.degree ≤ d := by
  rw [Finsupp.degree_eq_sum]
  have he : e.val.sum (fun _ a => a) ≤ d := e.property
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at he

/-- Homogenize every monomial in a fixed truncation by inserting the complementary
power of the new coordinate. -/
noncomputable def homogenizeAt (d : ℕ) (p : MvPolynomial σ R) : MvPolynomial (Option σ) R :=
  ∑ e : TruncatedExponent σ d,
    rename some (monomial e.val (p.coeff e.val)) * X none ^ (d - e.val.degree)

/-- The homogenization has its asserted projective degree. -/
theorem homogenizeAt_isHomogeneous (d : ℕ) (p : MvPolynomial σ R) :
    (homogenizeAt d p).IsHomogeneous d := by
  apply IsHomogeneous.sum
  intro e _
  have ha : (rename some (monomial e.val (p.coeff e.val))).IsHomogeneous e.val.degree :=
    (isHomogeneous_monomial _ rfl).rename_isHomogeneous
  have hb := (isHomogeneous_X R (none : Option σ)).pow (d - e.val.degree)
  simpa only [one_mul, Nat.add_sub_of_le (truncatedExponent_degree_le e)] using ha.mul hb

/-- Coefficient homomorphisms preserve the fixed set of monomials used in homogenization. -/
theorem map_homogenizeAt {S : Type*} [CommSemiring S] (f : R →+* S)
    (d : ℕ) (p : MvPolynomial σ R) :
    map f (homogenizeAt d p) = homogenizeAt d (map f p) := by
  simp only [homogenizeAt, map_sum, map_mul, map_pow, map_rename, map_monomial, map_X, coeff_map]

/-- On the standard affine chart, evaluation recovers the given polynomial. -/
theorem aeval_homogenizeAt_affine (p : MvPolynomial σ R) {d : ℕ} (hp : p.totalDegree ≤ d)
    (x : σ → R) : aeval (projectiveLift 1 x) (homogenizeAt d p) = aeval x p := by
  simp only [homogenizeAt, map_sum, map_mul, map_pow, aeval_rename, aeval_X, projectiveLift_none,
    one_pow, mul_one]
  change (∑ e : TruncatedExponent σ d, aeval x (monomial e.val (p.coeff e.val))) = aeval x p
  rw [← map_sum, eq_sum_truncated_monomials _ hp]

/-- On the hyperplane at infinity, only the top homogeneous part contributes. -/
theorem aeval_homogenizeAt_infinity (p : MvPolynomial σ R) (d : ℕ) (x : σ → R) :
    aeval (projectiveLift 0 x) (homogenizeAt d p) = aeval x (homogeneousComponent d p) := by
  have hp := (homogeneousComponent_isHomogeneous d p).totalDegree_le
  conv_rhs => rw [← eq_sum_truncated_monomials _ hp, map_sum]
  rw [homogenizeAt, map_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [coeff_homogeneousComponent]
  simp only [map_mul, map_pow, aeval_rename, aeval_X, projectiveLift_none]
  change aeval x (monomial e.val (p.coeff e.val)) * 0 ^ (d - e.val.degree) = _
  by_cases he : e.val.degree = d
  · rw [he, Nat.sub_self, pow_zero, mul_one, ite_eq_left rfl]
  · have hpos : 0 < d - e.val.degree := by
      have hle := truncatedExponent_degree_le e
      omega
    rw [zero_pow hpos.ne', mul_zero, ite_eq_right he]
    simp

end PolynomialSystems
