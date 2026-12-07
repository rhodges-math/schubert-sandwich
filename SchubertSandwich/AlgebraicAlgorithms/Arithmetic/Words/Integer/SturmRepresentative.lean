import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Integer.GcdRepresentative
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Arithmetic.DeterminantSigns

/-! # Recover the full chain from the integer determinant rows -/

namespace PolynomialSystems

open RelativizedClasses Polynomial
open scoped Polynomial

private abbrev ratMap := Int.castRingHom ℚ

/-- Multiplying both polynomials by a positive scalar preserves every endpoint sign. -/
theorem orderedSturmSignList_C_mul_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {c : K} (hc : 0 < c) (p q : K[X]) (x : K) :
    orderedSturmSignList (C c * p) (C c * q) x = orderedSturmSignList p q x := by
  unfold orderedSturmSignList
  rw [sturmSeq_mul_left (C_ne_zero.mpr hc.ne') p q, List.map_map]
  congr 1
  funext r
  simp only [Function.comp_apply, eval_mul, eval_C]
  rcases lt_trichotomy (r.eval x) 0 with h | h | h
  · rw [orderedEvaluationSign_neg (mul_neg_of_pos_of_neg hc h), orderedEvaluationSign_neg h]
  · rw [h, mul_zero]
  · rw [orderedEvaluationSign_pos (mul_pos hc h), orderedEvaluationSign_pos h]

end PolynomialSystems