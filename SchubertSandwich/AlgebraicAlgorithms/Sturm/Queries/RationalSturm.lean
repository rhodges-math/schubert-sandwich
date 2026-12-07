import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Query
import Mathlib.Data.Rat.Cast.Order

/-! # Exact rational computation of signed real-root queries -/

namespace PolynomialSystems

open Polynomial
open scoped BigOperators

/-- A field embedding commutes with the signed Euclidean remainder chain. -/
theorem sturmSeq_map {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L]
    (f : K →+* L) (p q : Polynomial K) :
    sturmSeq (p.map f) (q.map f) = (sturmSeq p q).map (Polynomial.map f) := by
  induction p, q using sturmSeq.induct
  next q => simp
  next p q hp ih =>
    have hmap : p.map f ≠ 0 := Polynomial.map_ne_zero hp
    rw [sturmSeq_cons hmap, sturmSeq_cons hp, List.map_cons, ← Polynomial.map_neg,
      ← Polynomial.map_mod, ih]

/-- A Boolean nonzero rational sign, with zero encoded by none. -/
def rationalEvaluationSign (q : ℚ) : Option Bool :=
  if q = 0 then none else some (decide (0 < q))

/-- The rational and real signs of an embedded rational number agree. -/
theorem evaluationSign_ratCast (q : ℚ) : evaluationSign (q : ℝ) = rationalEvaluationSign q := by
  simp [evaluationSign, rationalEvaluationSign]

private theorem evaluationSign_negOne_pow_ratCast (k : ℕ) (q : ℚ) :
    evaluationSign ((-1) ^ k * (q : ℝ)) = rationalEvaluationSign ((-1) ^ k * q) := by
  rw [← evaluationSign_ratCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one]

end PolynomialSystems
