import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.OuterPencil.EquationAddress
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Radix.Convolution

/-! # The already computed stationary coefficient in the outer pencil -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

variable {n b : ℕ}

/-- Every active outer-pencil operand reads the exact prior stationary coefficient. -/
theorem outerPencilStationaryCoeff_of_exponents {q B outer inner : ℕ} (hB : 1 < B)
    (hCap : B ^ (n + 1 + (b + 2)) ≤ 2 ^ q)
    (P : MvPolynomial (Fin n) (Polynomial (MvPolynomial (Fin b) ℤ)))
    (hDegree : (flattenStationarity n b P).totalDegree < B)
    (j : Fin n) (e : Fin n →₀ ℕ) (t : Option (Fin n) →₀ ℕ) (u : Fin b →₀ ℕ)
    (he : ∀ i, e i < B) (ht : ∀ i, t i < B) (ho : outer < B) (hi : inner < B) (hu : ∀ i, u i < B)
    (hShift : e j + 1 < B) :
    let pos := outerPencilEquationPosition q B j e t outer inner u
    let a := outerPencilAddress q n B pos
    (radixWordPolynomial (q := q) B (flattenStationarity n b P)).coeff a.priorIndex =
      ((((P.coeff (e + Finsupp.single j 1)).coeff inner).coeff u : ℤ) : Word q) := by
  intro pos a
  let f := e + Finsupp.single j 1
  have h := outerPencilAddress_of_exponents hB hCap j e t u he ht ho hi hu
  dsimp only at h
  have hp : a.priorIndex = inner + B * (radixExponent B f + B ^ n * radixExponent B u) :=
    congrArg OuterPencilAddress.priorIndex h
  rw [hp, radixWordPolynomial, Polynomial.coeff_map,
    flattenStationarity_radixCoeff hB P hDegree f u (shiftedSpatial_digits e j he hShift) hi hu]
  rfl

end RelativizedClasses
