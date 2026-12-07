import SchubertSandwich.SchubertPolynomials.Products.FiniteConvolution
import SchubertSandwich.SchubertIntersections.MonkCutConvolution
import SchubertSandwich.SchubertIntersections.IdentityCoefficient

/-! # Generic intersection counts and polynomial coefficients

The identity intersection and the geometric cut convolution characterize the
generic count in the finite coinvariant basis. Divisor generation therefore
identifies that count with the integral Schubert polynomial structure constant.
-/

namespace SchubertIntersections

open FinitaryPerm SchubertPolynomial Schubert.FinPermutation
open scoped Classical BigOperators

/-- The generic finite-rank Schubert intersection count is its integral polynomial coefficient. -/
theorem schubertCoefficient_eq_structureConst {n : ℕ} (u v w : Equiv.Perm (Fin n)) :
    (schubertCoefficient u v w : ℤ) =
      structureConst (ofFinite n u) (ofFinite n v) (ofFinite n w) := by
  by_cases hdegree : length w = length u + length v
  · have h := divisor_convolution_unique (coinvariantSchubertBasis ℤ n)
      (1 : Equiv.Perm (Fin n)) (coinvariantSchubertBasis_one n)
      (coinvariantDivisor ℤ) (coinvariantDivisor_aeval_surjective n)
      Schubert.FinPermutation.MonkCover length (fun _ x y hxy => hxy.length)
      (coinvariantDivisor_mul_basis (R := ℤ))
      (fun y z => (schubertCoefficient u y z : ℤ))
      (fun y z => structureConst (ofFinite n u) (ofFinite n y) (ofFinite n z))
      (fun z => by
        rw [schubertCoefficient_identity, ofFinite_one, structureConst_one_right]
        by_cases he : u = z
        · subst z
          simp only [ite_true, Nat.cast_one]
        · rw [ite_eq_right he,
            ite_eq_right (fun hx => he (ofFinite_injective n hx)), Nat.cast_zero])
      (fun cut y z => by
        exact_mod_cast schubertCoefficient_cutConvolution cut u y z)
      (fun cut y z => structureConst_finite_cutConvolution cut u y z)
    exact congrFun (congrFun h v) w
  · rw [schubertCoefficient_of_not_balanced u v w hdegree, Nat.cast_zero,
      structureConst_finite_of_not_balanced u v w hdegree]

end SchubertIntersections
