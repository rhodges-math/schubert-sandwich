import SchubertSandwich.PolynomialSystems.Elimination.SymbolicResultant
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.RingDivision

/-! # Affine roots produce monic linear factors of the resultant -/

namespace PolynomialSystems

open MvPolynomial

variable {K : Type*} [Field K] {n : ℕ}

/-- The dot product with an affine point, as a polynomial in the linear-form variables. -/
noncomputable def affineLinearTail (x : Fin n → K) : MvPolynomial (Fin n) K :=
  ∑ i, C (x i) * X i

private theorem affineLinearTail_isHomogeneous (x : Fin n → K) :
    (affineLinearTail x).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro i _
  exact (isHomogeneous_X _ _).C_mul _

/-- The linear-form coefficients recover the affine point. -/
theorem affineLinearTail_injective : Function.Injective (affineLinearTail (K := K) (n := n)) := by
  intro x y he
  funext j
  have hcoeff (u : Fin n → K) : (affineLinearTail u).coeff (Finsupp.single j 1) = u j := by
    rw [affineLinearTail, coeff_sum, Finset.sum_eq_single j]
    · simp [X, C_mul_monomial]
    · intro i _ hi
      have hne : Finsupp.single i (1 : ℕ) ≠ Finsupp.single j 1 := by
        intro h
        have hc := congrArg (fun e : Fin n →₀ ℕ => e i) h
        simp [hi] at hc
      simp [X, C_mul_monomial, coeff_monomial, hne]
    · simp
  rw [← hcoeff x, ← hcoeff y, he]

private theorem eval_affineLinearTail (u x : Fin n → K) :
    aeval x (resultantLinear (projectiveLift (-aeval u (affineLinearTail x)) u)) = 0 := by
  simp [resultantLinear, affineLinearTail, mul_comm]

private theorem optionPolynomial_eval_substitute (P : MvPolynomial (Option (Fin n)) K)
    (s : MvPolynomial (Fin n) K) :
    ((optionEquivLeft K (Fin n)) P).eval s = aeval (projectiveLift s X) P := by
  let f : MvPolynomial (Option (Fin n)) K →+* MvPolynomial (Fin n) K :=
    (Polynomial.evalRingHom s).comp (optionEquivLeft K (Fin n)).toRingHom
  let g : MvPolynomial (Option (Fin n)) K →+* MvPolynomial (Fin n) K :=
    (aeval (projectiveLift s X)).toRingHom
  have hfg : f = g := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [f, g, optionEquivLeft_C]
    · intro i
      cases i with
      | none => simp [f, g, optionEquivLeft_X_none]
      | some i => simp [f, g, optionEquivLeft_X_some]
  exact DFunLike.congr_fun hfg P

/-- A root of the affine polynomial system gives a root of the resultant viewed as a
polynomial in the homogenizing variable. -/
theorem isRoot_symbolicResultant_of_affine_root [Infinite K]
    (f : Fin n → MvPolynomial (Fin n) K) (d : ℕ) (hf : ∀ i, (f i).totalDegree ≤ d)
    (x : Fin n → K) (hx : ∀ i, aeval x (f i) = 0) :
    ((optionEquivLeft K (Fin n)) (symbolicResultant f d)).IsRoot (-affineLinearTail x) := by
  let P := symbolicResultant f d
  let s := -affineLinearTail x
  let vars : Option (Fin n) → MvPolynomial (Fin n) K := projectiveLift s X
  have hs : s.IsHomogeneous 1 := (affineLinearTail_isHomogeneous x).neg
  have hv (j : Option (Fin n)) : (vars j).IsHomogeneous 1 := by
    cases j
    · exact hs
    · exact isHomogeneous_X _ _
  have hP : (aeval vars P).IsHomogeneous (1 * d ^ n) := (symbolicResultant_degree f d).aeval vars hv
  change ((optionEquivLeft K (Fin n)) P).eval s = 0
  rw [optionPolynomial_eval_substitute]
  apply hP.eq_zero_of_forall_eval_eq_zero
  intro u
  have he : (aeval u).comp (aeval vars) = aeval (fun j => aeval u (vars j)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  have hu : (fun j => aeval u (vars j)) = projectiveLift (-aeval u (affineLinearTail x)) u := by
    funext j
    cases j <;> simp [vars, s]
  change aeval u (aeval vars P) = 0
  change ((aeval u).comp (aeval vars)) P = 0
  rw [he, hu, show P = symbolicResultant f d from rfl, aeval_symbolicResultant]
  exact affineResultant_zero_of_common_root f d hf _ x hx (eval_affineLinearTail u x)

end PolynomialSystems
