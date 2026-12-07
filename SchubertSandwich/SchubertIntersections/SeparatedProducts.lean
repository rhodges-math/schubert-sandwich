import SchubertSandwich.SchubertIntersections.MonkPaths
import SchubertSandwich.SchubertIntersections.SeparatedCovers

/-! # Simple products at separated cuts

Every earlier simple factor fixes the suffix of the next cut. Thus a separated
prefix has exactly one possible extension across that cut, by its simple swap.
-/

namespace SchubertIntersections

open Schubert.FinPermutation

/-- Multiply the simple reflections of the cut family in increasing index order. -/
def simpleCutProduct {n m : ℕ} (cuts : Fin m → Fin (n - 1)) : Equiv.Perm (Fin n) :=
  ((List.ofFn cuts).map (fun k => adjacentTransposition (adjacentPositionOfIndex k))).prod

end SchubertIntersections
