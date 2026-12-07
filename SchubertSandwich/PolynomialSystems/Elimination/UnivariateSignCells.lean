import SchubertSandwich.PolynomialSystems.Elimination.ThomSigns
import Mathlib.Basic.Sign.Basic

/-! # Derivative sign vectors separate connected univariate cells -/

namespace PolynomialSystems

open Function Polynomial Set RealAlgebraicSets

variable {ι : Type*} {D : ℕ}

/-- Equality of the three-valued signs is equivalent to the same-sign relation. -/
theorem sign_eq_iff_sameSign (x y : ℝ) :
    SignType.sign x = SignType.sign y ↔ SameSign x y := by
  rcases lt_trichotomy x 0 with hx | hx | hx <;>
    rcases lt_trichotomy y 0 with hy | hy | hy <;>
    simp_all [SameSign, le_of_lt, not_le_of_gt]

/-- A derivative sign vector of a finite polynomial family at a real point. -/
noncomputable def derivativeSignVector (p : ι → Polynomial ℝ) (D : ℕ) (x : ℝ)
    (i : ι × Fin (D + 1)) : SignType :=
  SignType.sign ((derivative^[i.2.val] (p i.1)).eval x)

private theorem all_derivative_signs_eq (p : ι → Polynomial ℝ)
    (hD : ∀ i, (p i).natDegree ≤ D) {x y : ℝ}
    (h : derivativeSignVector p D x = derivativeSignVector p D y) (i : ι) (j : ℕ) :
    SameSign ((derivative^[j] (p i)).eval x) ((derivative^[j] (p i)).eval y) := by
  apply (sign_eq_iff_sameSign _ _).mp
  by_cases hj : j ≤ D
  · exact congrFun h (i, ⟨j, Nat.lt_succ_of_le hj⟩)
  · rw [iterate_derivative_eq_zero ((hD i).trans_lt (lt_of_not_ge hj))]
    simp only [Polynomial.eval_zero]

/-- Every realization set of the derivative signs is an interval, possibly a
singleton or the empty set. -/
theorem derivativeSignRegion_ordConnected (p : ι → Polynomial ℝ)
    (hD : ∀ i, (p i).natDegree ≤ D) (s : ι × Fin (D + 1) → SignType) :
    Set.OrdConnected {x | derivativeSignVector p D x = s} := by
  constructor
  intro x hx y hy z hz
  change derivativeSignVector p D x = s at hx
  change derivativeSignVector p D y = s at hy
  change derivativeSignVector p D z = s
  have h := all_derivative_signs_eq p hD (hx.trans hy.symm)
  rw [← hx]
  funext i
  obtain ⟨i, j⟩ := i
  have H := sameSign_eval_of_same_derivative_signs (derivative^[j.val] (p i)) (hz.1.trans hz.2)
    (fun k => by
      simpa only [Function.iterate_add_apply] using h i (k + j.val)) hz
  exact ((sign_eq_iff_sameSign _ _).mpr H).symm

/-- A nonempty derivative-sign cell is contained in the original sign
component of any of its points. -/
theorem derivativeSignRegion_subset_component (p : ι → Polynomial ℝ)
    (hD : ∀ i, (p i).natDegree ≤ D) (x : ℝ) :
    {y | derivativeSignVector p D y = derivativeSignVector p D x} ⊆
      connectedComponentIn {y | ∀ i, SignType.sign ((p i).eval y) = SignType.sign ((p i).eval x)}
        x := by
  apply (derivativeSignRegion_ordConnected p hD _).isPreconnected.subset_connectedComponentIn
  · rfl
  · intro y hy i
    exact congrFun hy (i, (0 : Fin (D + 1)))

end PolynomialSystems
