import SchubertSandwich.RealAlgebraicSets.Roadmaps.DefinableComponentCover
import Mathlib.Data.Fintype.EquivFin

/-! # Finite connected covers of definable sets -/

namespace RealAlgebraicSets

open Set PolynomialSystems

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}

/-- Data for a finite cover by nonempty definably connected sets. -/
structure FiniteDefinableConnectedCover (A : Set (Fin n → K)) where
  /-- Number of cover members. -/
  count : ℕ
  /-- Polynomial descriptions of the members. -/
  member : Fin count → PolynomiallyDefinableSet K n
  /-- Each member is definably connected. -/
  connected : ∀ i, IsDefinablyConnected (member i).points
  /-- The union of the members equals the covered set. -/
  union_eq : (⋃ i, (member i).points) = A

end RealAlgebraicSets
