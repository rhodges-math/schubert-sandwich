import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Basic.Real.Basic

/-! # Polynomial constraints for arithmetic gates

Every gate contributes an output variable and a constraint of degree at most
two. For division the denominator is nonzero on the domain of evaluation,
and multiplying the equation by it recovers the division operation.
-/

namespace RealAlgebraicSets

open MvPolynomial

/-- An arithmetic gate reads a finite set of named wires and writes one output wire. -/
inductive ArithmeticGate (σ : Type*) where
  | constant (c : ℝ)
  | add (left right : σ)
  | sub (left right : σ)
  | mul (left right : σ)
  | div (numerator denominator : σ)

end RealAlgebraicSets
