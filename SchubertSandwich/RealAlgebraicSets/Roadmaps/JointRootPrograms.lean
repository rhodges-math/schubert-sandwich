import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmSamplingPrograms
import SchubertSandwich.PolynomialSystems.Elimination.OrderedSturmSquarefree

/-! # A polynomial program containing all nontrivial fiber roots -/

namespace PolynomialSystems.CoefficientProgram

open Polynomial Finset
open scoped Classical

variable {m D a : ℕ}

private def ignoreZero (P : CoefficientProgram m D) : CoefficientProgram m D :=
  fun i => P.selectDegree (fun _ => P i) (monomialProgram 0 (.constant 1) i)

private theorem polynomial_ignoreZero {K : Type*} [Field K] [LinearOrder K]
    (P : CoefficientProgram m D) (x : Fin m → K) :
    (ignoreZero P).polynomial x = if P.polynomial x = 0 then 1 else P.polynomial x := by
  classical
  by_cases h : P.polynomial x = 0
  · rw [ite_eq_left h, ← show (monomialProgram (D := D) 0 (.constant 1)).polynomial x = 1 by
      simp [OrderedFieldExpr.eval]]
    apply polynomial_eq_of_coeff_eq _ _ (natDegree_polynomial_le _ _)
    intro i
    exact (selectDegree_eval_zero _ _ _ _ h).trans (coeff_polynomial _ _ _).symm
  · rw [ite_eq_right h]
    apply polynomial_eq_of_coeff_eq _ _ (natDegree_polynomial_le _ _)
    intro i
    exact (selectDegree_eval_ne_zero _ _ _ _ h).trans (coeff_polynomial _ _ _).symm

/-- Multiply the univariate polynomials of a family, treating each
identically zero member as a unit. -/
def jointRootPolynomial : {a : ℕ} → (Fin a → CoefficientProgram m D) → CoefficientProgram m (D * a)
  | 0, _ => monomialProgram 0 (.constant 1)
  | a + 1, P => ((jointRootPolynomial (P ∘ Fin.castSucc)).mul (ignoreZero (P (Fin.last a)))).resize
      (D * (a + 1))

/-- The joint polynomial evaluates to the indicated product. -/
theorem polynomial_jointRootPolynomial {K : Type*} [Field K] [LinearOrder K]
    (P : Fin a → CoefficientProgram m D) (x : Fin m → K) :
    (jointRootPolynomial P).polynomial x =
      ∏ i, if (P i).polynomial x = 0 then 1 else (P i).polynomial x := by
  induction a with
  | zero =>
    simp [jointRootPolynomial, OrderedFieldExpr.eval]
  | succ a ih =>
    rw [jointRootPolynomial, polynomial_resize, polynomial_mul, polynomial_ignoreZero, ih,
      Fin.prod_univ_castSucc]
    · rfl
    · exact (natDegree_polynomial_le _ _).trans_eq (Nat.mul_succ _ _).symm

private theorem polynomial_jointRootPolynomial_ne_zero {K : Type*} [Field K] [LinearOrder K]
    (P : Fin a → CoefficientProgram m D) (x : Fin m → K) :
    (jointRootPolynomial P).polynomial x ≠ 0 := by
  rw [polynomial_jointRootPolynomial]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => by split_ifs with h <;> simp [h])

/-- The checked squarefree reduction preserves precisely the union of
the roots of the nonzero members. -/
theorem jointRootPolynomial_squarefree_spec {K : Type*} [Field K] [LinearOrder K] [CharZero K]
    (P : Fin a → CoefficientProgram m D) (x : Fin m → K) :
    let q := ((jointRootPolynomial P).squarefree).polynomial x
    q.Separable ∧ ∀ t : K, q.IsRoot t ↔
      ∃ i, (P i).polynomial x ≠ 0 ∧ ((P i).polynomial x).IsRoot t := by
  have hp := polynomial_jointRootPolynomial_ne_zero P x
  dsimp only
  rw [polynomial_squarefree]
  refine ⟨separable_squarefreeQueryPolynomial hp, fun t => ?_⟩
  rw [isRoot_squarefreeQueryPolynomial_iff hp, polynomial_jointRootPolynomial]
  simp only [Polynomial.IsRoot, Polynomial.eval_prod]
  rw [Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and]
  apply exists_congr
  intro i
  by_cases h : (P i).polynomial x = 0 <;> simp [h]

end PolynomialSystems.CoefficientProgram
