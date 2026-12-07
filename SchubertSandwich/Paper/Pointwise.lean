import SchubertSandwich.Paper.DyadicPointwise
import SchubertSandwich.Paper.CertifiedMeshes

/-! # Pointwise Schubert sandwich inequalities

Finite generic active fibers give both witness inequalities. The lower events are
open and the upper events are closed, so the inequalities extend to every target in B,
including critical targets and targets with exceptional fibers.
-/

namespace Sandwich

open Set CompactIncidence Schubert.FinPermutation CubeCovers

/-- Every target in B has lower and upper common-witness counts bounding the coefficient. -/
theorem pointwise (n : ℕ) (hn : 2 ≤ n) (u v w : Equiv.Perm (Fin n))
    (hb : length w = length u + length v) (s : ℕ)
    (coeffs : SourceIndex n s → RationalAffineData (coordinateDimension n))
    (hdata : ∀ index, (coeffs index).Approximates
      (schubertCoords u v w hb) (schubertBranchMarker u v w hb)
      (fun i => (sourceCenter n s index i : ℝ)) (targetMesh n s))
    (t : Fin (coordinateDimension n) → ℝ) (ht : t ∈ targetBox n) :
    (lowerWitnesses coeffs t).card ≤ SchubertIntersections.schubertCoefficient u v w ∧
      SchubertIntersections.schubertCoefficient u v w ≤ (upperWitnesses coeffs t).card :=
  dyadicPointwise n hn u v w hb (sourcePrecision n s)
    (meshMargins (by omega : 0 < n) s).1 coeffs hdata t ht

end Sandwich
