import SchubertSandwich.SchubertPolynomials.Products.DivisorUniqueness

/-! # Positive rank pieces are spanned by divisor products

The projection to a basis rank intertwines divisor multiplication with the
preceding-rank projection. Polynomial induction in the divisor generators
then shows that the rank `L + 1` basis vectors are spanned by products of
a divisor with a rank `L` basis vector.
-/

namespace SchubertPolynomial

open scoped Classical BigOperators

noncomputable section

/-- Projection onto the basis vectors of a specified natural-number rank. -/
def basisRankProjection {R A S : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (basis : Module.Basis S R A) (rank : S → ℕ) (level : ℕ) : A →ₗ[R] A :=
  basis.constr R (fun v => if rank v = level then basis v else 0)

/-- A basis-rank projection keeps precisely the basis vectors of that rank. -/
@[simp] private theorem basisRankProjection_basis
    {R A S : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (basis : Module.Basis S R A) (rank : S → ℕ) (level : ℕ) (v : S) :
    basisRankProjection basis rank level (basis v) =
      if rank v = level then basis v else 0 :=
  basis.constr_basis R _ v

end

end SchubertPolynomial
