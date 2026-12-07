import Mathlib.Analysis.Polynomial.Order
import Mathlib.Analysis.Real.Sqrt
import Mathlib.FieldTheory.IsRealClosed.Basic

/-! # Real closedness of the field of real numbers -/

namespace RealAlgebraicSets

open Polynomial

/-- An odd-degree real polynomial has a real root. With no root, its
leading coefficient prescribes opposite signs at the same point. -/
theorem exists_real_root_of_odd_natDegree {p : Polynomial ℝ} (hodd : Odd p.natDegree) :
    ∃ x, p.IsRoot x := by
  by_contra! hn
  have hleft : ∀ x, p.IsRoot x → x < 0 := fun x hx => (hn x hx).elim
  have hright : ∀ x, p.IsRoot x → 0 < x := fun x hx => (hn x hx).elim
  have hpar : Odd (p.natDegree : ℤ) := by exact_mod_cast hodd
  rcases le_total 0 p.leadingCoeff with hc | hc
  · have hpos := zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg hleft hc
    have hneg := zero_lt_negOnePow_mul_eval_of_lt_roots_of_leadingCoeff_nonneg hright hc
    rw [Int.negOnePow_odd _ hpar] at hneg
    simp at hneg
    exact (not_lt_of_ge hpos.le) hneg
  · have hneg := eval_lt_zero_of_roots_lt_of_leadingCoeff_nonpos hleft hc
    have hpos := negOnePow_mul_eval_lt_zero_of_lt_roots_of_leadingCoeff_nonpos hright hc
    rw [Int.negOnePow_odd _ hpar] at hpos
    simp at hpos
    exact (not_lt_of_ge hpos.le) hneg

/-- The ordered field of real numbers satisfies the real-closed-field axioms. -/
theorem isRealClosed_real : IsRealClosed ℝ :=
  IsRealClosed.of_linearOrderedField (fun h => (Real.isSquare_iff).mpr h)
    (fun h => exists_real_root_of_odd_natDegree h)

end RealAlgebraicSets
