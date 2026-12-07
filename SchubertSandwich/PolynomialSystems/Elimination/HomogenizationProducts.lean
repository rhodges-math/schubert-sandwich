import SchubertSandwich.PolynomialSystems.Elimination.HomogeneousScaling
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots

/-! # Multiplication of homogenized polynomials -/

namespace PolynomialSystems

open MvPolynomial

variable {σ K : Type*} [Field K] [Infinite K]

/-- Homogeneous polynomials of the same degree agree when they agree on the affine chart. -/
theorem homogeneous_eq_of_affine_eval {P Q : MvPolynomial (Option σ) K} {d : ℕ}
    (hP : P.IsHomogeneous d) (hQ : Q.IsHomogeneous d)
    (he : ∀ x : σ → K, aeval (projectiveLift 1 x) P = aeval (projectiveLift 1 x) Q) : P = Q := by
  apply sub_eq_zero.mp
  let H := P - Q
  have hH : H.IsHomogeneous d := hP.sub hQ
  change H = 0
  apply hH.eq_zero_of_forall_eval_eq_zero
  intro v
  let x := fun i => v (some i)
  let p := Polynomial.map (MvPolynomial.eval x) (optionEquivLeft K σ H)
  have hp (t : K) : p.eval t = aeval (projectiveLift t x) H :=
    (optionEquivLeft_elim_eval K σ x t H).symm
  have hvanishes (t : K) (ht : t ≠ 0) : p.IsRoot t := by
    change p.eval t = 0
    rw [hp]
    have ht' : projectiveLift t x none ≠ 0 := ht
    conv_lhs => rw [projectiveLift_affine_eq (projectiveLift t x) ht']
    rw [aeval_homogeneous_scale hH]
    change t ^ d * aeval (projectiveLift 1 (fun i => x i / t)) (P - Q) = 0
    rw [map_sub, he, sub_self, mul_zero]
  have hp0 : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p
    ((Set.infinite_univ.sdiff (Set.finite_singleton (0 : K))).mono fun t ht => hvanishes t ht.2)
  have hv : projectiveLift (v none) x = v := by
    funext i
    cases i <;> rfl
  change aeval v H = 0
  rw [← hv, ← hp, hp0, Polynomial.eval_zero]

variable [Fintype σ]

/-- Homogenization of a product at the sum of the chosen degrees is the product of the
two homogenizations. -/
theorem homogenizeAt_mul {p q : MvPolynomial σ K} {d e : ℕ}
    (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ e) :
    homogenizeAt (d + e) (p * q) = homogenizeAt d p * homogenizeAt e q := by
  have hpq := (totalDegree_mul p q).trans (Nat.add_le_add hp hq)
  apply homogeneous_eq_of_affine_eval (homogenizeAt_isHomogeneous _ _)
    ((homogenizeAt_isHomogeneous d p).mul (homogenizeAt_isHomogeneous e q))
  intro x
  rw [aeval_homogenizeAt_affine _ hpq, map_mul, map_mul,
    aeval_homogenizeAt_affine _ hp, aeval_homogenizeAt_affine _ hq]

end PolynomialSystems
