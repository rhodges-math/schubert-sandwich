import SchubertSandwich.PolynomialSystems.Elimination.NestedCoefficients
import Mathlib.Algebra.MvPolynomial.Equiv

/-! # Flatten the two deformation parameters into ordinary exponent coordinates -/

namespace PolynomialSystems

open MvPolynomial

variable {R : Type*} [CommRing R]

/-- The two deformation parameters are the first two variables of the flat
coefficient polynomial, in outer-to-inner order. -/
noncomputable def flattenParameterPair (n : ℕ) :
    Polynomial (Polynomial (MvPolynomial (Fin n) R)) →+* MvPolynomial (Fin (n + 2)) R :=
  ((finSuccEquiv R (n + 1)).symm.toRingHom).comp
    (Polynomial.mapRingHom (finSuccEquiv R n).symm.toRingHom)

/-- The two lowest coefficient indices of the flattened polynomial recover the two nested polynomial
indices. -/
theorem flattenParameterPair_coeff {n : ℕ}
    (p : Polynomial (Polynomial (MvPolynomial (Fin n) R))) (a b : ℕ) (e : Fin n →₀ ℕ) :
    (flattenParameterPair n p).coeff ((e.cons b).cons a) = ((p.coeff a).coeff b).coeff e := by
  rw [← finSuccEquiv_coeff_coeff]
  change ((Polynomial.coeff ((finSuccEquiv R (n + 1))
    ((finSuccEquiv R (n + 1)).symm (p.map (finSuccEquiv R n).symm.toRingHom))) a)).coeff
    (e.cons b) = _
  rw [AlgEquiv.apply_symm_apply, Polynomial.coeff_map, ← finSuccEquiv_coeff_coeff]
  change (((finSuccEquiv R n) ((finSuccEquiv R n).symm (p.coeff a))).coeff b).coeff e = _
  rw [AlgEquiv.apply_symm_apply]

/-- The flat coefficient lookup preserves both orders in the symbolic resultant. -/
theorem flattenParameterPair_nestedCoeff {σ : Type*} {n : ℕ}
    (p : MvPolynomial σ (Polynomial (Polynomial (MvPolynomial (Fin n) R))))
    (a b : ℕ) (e : Fin n →₀ ℕ) (x : σ →₀ ℕ) :
    ((map (flattenParameterPair n) p).coeff x).coeff ((e.cons b).cons a) =
      ((nestedCoefficient p a b).coeff x).coeff e := by
  rw [coeff_map, flattenParameterPair_coeff, coeff_nestedCoefficient]

end PolynomialSystems
