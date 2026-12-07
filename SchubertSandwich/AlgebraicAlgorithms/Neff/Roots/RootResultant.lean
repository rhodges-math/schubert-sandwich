
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! # Resultants of a polynomial with known linear factors -/

namespace PolynomialSystems

open Polynomial Finset
open scoped Polynomial BigOperators

/-- The resultant with a split polynomial is the product of the evaluations
at its indexed roots, with the leading factor raised to the declared degree. -/
theorem resultant_eq_lead_pow_prod_eval {ι : Type*} [Fintype ι] {q : ℂ[X]}
    (g : ℂ[X]) (roots : ι → ℂ) (lead : ℂ) (m : ℕ)
    (hg : g.natDegree ≤ m) (hq : q = C lead * ∏ i, (X - C (roots i))) :
    q.resultant g (Fintype.card ι) m = lead ^ m * ∏ i, g.eval (roots i) := by
  let f := fun i : ι => (X - C (roots i))
  have hproddeg : (∏ i, f i).natDegree = Fintype.card ι := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (roots i))]
    simp
  have hcoeff (i : ι) : (f i).leadingCoeff = 1 := (monic_X_sub_C _).leadingCoeff
  have hmonic : (∏ i, (f i).leadingCoeff) ≠ 0 := by simp [hcoeff]
  have hprod := resultant_prod_left univ f g m hmonic hg
  rw [hproddeg] at hprod
  simp only [f, natDegree_X_sub_C, resultant_X_sub_C_left g m _ hg] at hprod
  rw [hq, resultant_C_mul_left, hprod]

/-- At an indexed root the derivative is the leading factor times the product of the
differences to every other index. -/
theorem derivative_eval_eq_prod_differences {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℂ[X]} (roots : ι → ℂ) (lead : ℂ)
    (hq : q = C lead * ∏ i, (X - C (roots i))) (i : ι) :
    q.derivative.eval (roots i) = lead * ∏ j ∈ (univ : Finset ι).erase i, (roots i - roots j) := by
  let g := C lead * ∏ j ∈ (univ : Finset ι).erase i, (X - C (roots j))
  have hfac : q = (X - C (roots i)) * g := by
    rw [hq, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    dsimp [g]
    ring
  rw [hfac, derivative_mul]
  simp [g, eval_prod]

end PolynomialSystems
