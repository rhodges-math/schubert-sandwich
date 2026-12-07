import SchubertSandwich.PolynomialSystems.DecoderEncoding.ClearRationalAtoms

/-! # Real polynomial constraints with rational coefficients -/

namespace PolynomialSystems

open MvPolynomial

/-- A real polynomial of known rational coefficient origin. -/
def RationalPolynomial {σ : Type*} (p : MvPolynomial σ ℝ) : Prop :=
  ∃ q : MvPolynomial σ ℚ, map (Rat.castHom ℝ) q = p

/-- A rational scalar gives a rational polynomial. -/
theorem rationalPolynomial_C {σ : Type*} (c : ℚ) :
    RationalPolynomial (C (σ := σ) (c : ℝ)) :=
  ⟨C c, map_C _ _⟩

namespace RationalPolynomial

variable {σ : Type*} {p q : MvPolynomial σ ℝ}

end RationalPolynomial

end PolynomialSystems
