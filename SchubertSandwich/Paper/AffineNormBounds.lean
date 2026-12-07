import SchubertSandwich.Paper.DyadicCubeContraction

/-! # The derivative norm at the selected source subdivision -/

namespace Sandwich

open CompactIncidence Schubert.FinPermutation CubeCovers

/-- The rational Jacobian used by the verifier has sup operator norm at most K+1. -/
theorem norm_rational_jacobian_le {n s : ℕ} (_hn : 2 ≤ n) (u v w : Equiv.Perm (Fin n))
    (hb : length w = length u + length v) (index : SourceIndex n s)
    (data : RationalAffineData (coordinateDimension n))
    (hdata : data.Approximates (schubertCoords u v w hb) (schubertBranchMarker u v w hb)
      (fun i => (sourceCenter n s index i : ℝ)) (targetMesh n s)) :
    ‖data.realLinear‖ ≤ (coverBound n : ℝ) + 1 :=
  norm_dyadic_jacobian_le u v w hb (fun i => (sourceCenter n s index i : ℝ)) data hdata

end Sandwich
