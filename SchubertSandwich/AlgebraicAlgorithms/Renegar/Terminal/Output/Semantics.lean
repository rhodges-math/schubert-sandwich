import SchubertSandwich.RealAlgebraicSets.Elimination.OutputFromFreeState
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Output.IndexedDerivativeTable
import SchubertSandwich.PolynomialSystems.Elimination.FiniteUnivariateSamples

/-! # The accepted sample profiles describe the truth set of the free state -/

namespace PolynomialSystems

open Polynomial

/-- The indexed tests use the integer polynomials of the final free-coordinate state. -/
noncomputable def BlockState.freeProjectionDerivatives (state : BlockState []) (degree : ℕ) :
    Fin (state.tests * (degree + 1)) → Polynomial ℤ :=
  indexedDerivativeTest (fun i => freeCoordinatePolynomial (state.polynomial i)) degree

end PolynomialSystems
