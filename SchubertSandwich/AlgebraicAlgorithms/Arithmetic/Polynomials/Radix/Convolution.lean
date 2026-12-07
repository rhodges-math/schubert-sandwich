import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Radix.Polynomial
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.ConvolutionSeparated

/-! # A dense circuit for multivariate products with a common radix -/

namespace PolynomialSystems

open MvPolynomial RelativizedClasses
open scoped Polynomial

variable {n q : ℕ}

/-- Store the radix coefficients as fixed-width modular words. -/
noncomputable abbrev radixWordPolynomial (base : ℕ) (p : MvPolynomial (Fin n) ℤ) :
    (ZMod (2 ^ (2 ^ q)))[X] :=
  (radixPolynomial base p).map (Int.castRingHom _)

end PolynomialSystems
