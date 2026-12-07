import SchubertSandwich.PolynomialSystems.Elimination.MomentSystemAtInfinity
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # Moment constraints and elementary powers at the diagonal specialization -/

namespace PolynomialSystems

open MvPolynomial
open scoped Classical

variable {K : Type*} [CommRing K] {n : ℕ}

/-- A diagonal moment polynomial at a fixed integer row value. -/
noncomputable def diagonalMomentConstraint (d : ℕ) (a : K) : MvPolynomial (Fin n) K :=
  1 + ∑ j, C (a ^ (j.val + 1)) * X j ^ d

/-- The leading part of the moment constraint is its pure-power sum. -/
theorem diagonalMomentConstraint_top {d : ℕ} (hd : 0 < d) (a : K) :
    homogeneousComponent d (diagonalMomentConstraint d a : MvPolynomial (Fin n) K) =
      ∑ j, C (a ^ (j.val + 1)) * X j ^ d := by
  rw [diagonalMomentConstraint, map_add,
    homogeneousComponent_of_mem (isHomogeneous_one (Fin n) K), ite_eq_right hd.ne', zero_add]
  apply homogeneousComponent_eq_self
  apply IsHomogeneous.sum
  intro j _
  exact (isHomogeneous_X_pow j d).C_mul _

/-- Moment constraints respect their declared total-degree bound. -/
theorem diagonalMomentConstraint_degree_le (d : ℕ) (a : K) :
    (diagonalMomentConstraint d a : MvPolynomial (Fin n) K).totalDegree ≤ d := by
  apply (totalDegree_add _ _).trans
  refine max_le (by simp) (totalDegree_finsetSum_le ?_)
  intro j _
  exact ((isHomogeneous_X_pow j d).C_mul (a ^ (j.val + 1))).totalDegree_le

/-- The gradient separates its row constant from its common coordinate power. -/
theorem pderiv_diagonalMomentConstraint (d : ℕ) (a : K) (i : Fin n) :
    pderiv i (diagonalMomentConstraint d a) =
      C ((d : K) * a ^ (i.val + 1)) * X i ^ (d - 1) := by
  rw [diagonalMomentConstraint, map_add, Derivation.map_one_eq_zero, zero_add, map_sum,
    Finset.sum_eq_single i]
  · rw [pderiv_C_mul, pderiv_pow, pderiv_X_self, mul_one, map_mul]
    rw [show ((d : MvPolynomial (Fin n) K)) = C (d : K) from (map_natCast C d).symm]
    ac_rfl
  · intro j _ hji
    rw [pderiv_C_mul, pderiv_pow, pderiv_X_of_ne hji, mul_zero, mul_zero]
  · simp

/-- The elementary power polynomial indexed by the order of the symmetric sum. -/
noncomputable def elementaryPowerPolynomial (e ℓ : ℕ) : MvPolynomial (Fin n) K :=
  ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ, ∏ j ∈ A, X j ^ e

/-- Every term of an elementary power polynomial has the same degree. -/
theorem elementaryPowerPolynomial_homogeneous (e ℓ : ℕ) :
    (elementaryPowerPolynomial e ℓ : MvPolynomial (Fin n) K).IsHomogeneous (ℓ * e) := by
  apply IsHomogeneous.sum
  intro A hA
  have hp := IsHomogeneous.prod A (fun j : Fin n => (X j : MvPolynomial (Fin n) K) ^ e)
    (fun _ => e) (fun j _ => isHomogeneous_X_pow j e)
  simpa only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, (Finset.mem_powersetCard.mp hA).2]
    using hp

/-- Evaluation gives the elementary symmetric function of the coordinate powers. -/
theorem aeval_elementaryPowerPolynomial (e ℓ : ℕ) (x : Fin n → K) :
    aeval x (elementaryPowerPolynomial e ℓ : MvPolynomial (Fin n) K) =
      elementaryOfCoordinates (fun j => x j ^ e) ℓ := by
  simp only [elementaryPowerPolynomial, elementaryOfCoordinates, map_sum, map_prod, map_pow,
    aeval_X]

end PolynomialSystems
