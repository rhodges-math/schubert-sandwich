import SchubertSandwich.AlgebraicAlgorithms.Algebra.Flat.GradientEquations
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Polynomials.NestedPencilCoefficients

/-! # Coefficient layout of each flattened gradient equation -/

namespace PolynomialSystems

open MvPolynomial

variable {n b : ℕ}

private abbrev BasePolynomial (b : ℕ) := MvPolynomial (Fin b) ℤ

/-- The equation bank has no linear-form exponent. Its nonzero coefficients are
addressed by a spatial exponent and the two deformation and base exponents. -/
theorem flatGradientEquations_coeff
    (p : MvPolynomial (Fin n) (Polynomial (BasePolynomial b)))
    (g : MvPolynomial (Fin n) (BasePolynomial b)) (i : Fin n) (e : Fin n →₀ ℕ)
    (t : Option (Fin n) →₀ ℕ) (outer inner : ℕ) (u : Fin b →₀ ℕ) :
    ((flatGradientEquations p g i).coeff e).coeff (resultantFlatExponent t outer inner u) =
      if t = 0 then ((((gradientPencil p g i).coeff e).coeff outer).coeff inner).coeff u
        else 0 := by
  classical
  simp only [flatGradientEquations, coeff_map, flattenResultant_coeff, coeff_nestedCoefficient,
    coeff_C]
  by_cases h : t = 0
  · subst t
    simp only [ite_true]
  · simp only [h, Ne.symm h, ite_false, Polynomial.coeff_zero, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply]

/-- The coefficient formula separates the outer pencil cases and applies the derivative
multiplier. -/
theorem flatGradientEquations_coeff_pencil
    (p : MvPolynomial (Fin n) (Polynomial (BasePolynomial b)))
    (g : MvPolynomial (Fin n) (BasePolynomial b)) (i : Fin n) (e : Fin n →₀ ℕ)
    (t : Option (Fin n) →₀ ℕ) (outer inner : ℕ) (u : Fin b →₀ ℕ) :
    let f := e + Finsupp.single i 1
    ((flatGradientEquations p g i).coeff e).coeff (resultantFlatExponent t outer inner u) =
      if t = 0 then
        (match outer with
        | 0 => ((p.coeff f).coeff inner).coeff u
        | 1 => ((if inner = 0 then g.coeff f else 0) - (p.coeff f).coeff inner).coeff u
        | _ + 2 => 0) * ((e i + 1 : ℕ) : ℤ)
      else 0 := by
  intro f
  rw [flatGradientEquations_coeff, gradientPencil_nested_coeff]
  split
  · have h (a : BasePolynomial b) (c : ℕ) : (a * (c : BasePolynomial b)).coeff u = a.coeff u *
    (c : ℤ) := by
      rw [← map_natCast (C : ℤ →+* BasePolynomial b), mul_comm, coeff_C_mul, mul_comm]
    rw [h]
    cases outer with
    | zero => rfl
    | succ outer =>
      cases outer with
      | zero => rfl
      | succ outer => exact congrArg (fun s : ℤ => s * ((e i + 1 : ℕ) : ℤ)) (by simp)
  · rfl

end PolynomialSystems
