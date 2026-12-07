import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.QueryWordBankEval

/-! # Keep the coefficient and candidate registers next to the Tarski word bank -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial

/-- The query bank's depth is the source depth plus one routing layer and one degree-dispatch
depth. -/
theorem sturmQueryWordBank_depth (S : LayerSchedule) (q t base : ℕ)
    (columns : ℕ → ℕ → SturmEndpointColumns) :
    (sturmQueryWordBank S q t base columns).depth =
      S.depth + 1 + (sturmDegreeDispatch (bitSource S.width) q base (columns 0)).depth := by
  let W := sturmDegreeDispatch (bitSource S.width) q base (columns 0)
  change S.depth + (1 + W.depth) = S.depth + 1 + W.depth
  omega

/-- The query bank reserves one degree-dispatch workspace for each padded query. -/
theorem sturmQueryWordBank_width (S : LayerSchedule) (q t base : ℕ)
    (columns : ℕ → ℕ → SturmEndpointColumns) :
    (sturmQueryWordBank S q t base columns).width =
      2 ^ t * (sturmDegreeDispatch (bitSource S.width) q base (columns 0)).width := by
  let W := sturmDegreeDispatch (bitSource S.width) q base (columns 0)
  change max S.width (2 ^ t * W.width) = 2 ^ t * W.width
  have h : S.width ≤ W.width := W.literalCount_le
  exact max_eq_right (h.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)))

end RelativizedClasses
