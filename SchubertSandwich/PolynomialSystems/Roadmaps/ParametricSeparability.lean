import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.Separable
import SchubertSandwich.PolynomialSystems.Roadmaps.ResultantDegrees

/-! # A regular specialization certifies generic separability -/

namespace PolynomialSystems

open Polynomial

private theorem resultant_derivative_map_monic {R L : Type*} [CommRing R]
    [Field L] [CharZero L] (p : Polynomial R) (hp : p.Monic) (f : R →+* L) :
    resultant (p.map f) (p.map f).derivative =
      f (resultant p p.derivative p.natDegree (p.natDegree - 1)) := by
  rw [natDegree_derivative, hp.natDegree_map f, derivative_map, resultant_map_map]

end PolynomialSystems
