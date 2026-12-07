import Mathlib.Algebra.Ring.Pi
import SchubertSandwich.PolynomialSystems.Roadmaps.GermQuantifiers

/-! # Transfer of prenex polynomial formulas to germs

Both coefficients and coordinates may vary along the index set. Evaluating
the polynomial commutes with taking its germ, and finite Boolean operations
preserve eventual truth along the ultrafilter.
-/

namespace PolynomialSystems

open Filter MvPolynomial

variable {I A K : Type*} [CommSemiring A] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A sign test interpreted over an ordered field. -/
def signTestInField {L : Type*} [Zero L] [LE L] [LT L] (test : SignTest) (x : L) : Prop :=
  match test with
  | .lt => x < 0
  | .le => x ≤ 0
  | .eq => x = 0
  | .ne => x ≠ 0
  | .ge => 0 ≤ x
  | .gt => 0 < x

end PolynomialSystems
