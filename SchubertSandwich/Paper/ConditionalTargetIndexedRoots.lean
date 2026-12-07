import SchubertSandwich.Paper.ConditionalTargetEndpoint
import SchubertSandwich.AlgebraicAlgorithms.Neff.RealRoots.Indexed

/-! # Indexed approximants to endpoints in a univariate sign condition -/

namespace Sandwich

open PolynomialSystems RelativizedClasses Set

/-- The distinct real roots have a common indexed approximation machine. Each endpoint of a
compact component of the elimination output is a real root of an output atom. -/
theorem indexedEndpointRoots :
    NeffIndexedRealRootApproximation ∧
      ∀ (output : RealQEOutput) {y a b e : ℝ}, a ≤ b →
        connectedComponentIn {x | output.holds x} y = Icc a b → e = a ∨ e = b →
        ∃ p ∈ output.flatten, p.polynomial ≠ 0 ∧
          p.polynomial.eval₂ (Int.castRingHom ℝ) e = 0 :=
  ⟨neffIndexedRealRootApproximation, targetComponentEndpoint_root⟩

end Sandwich
