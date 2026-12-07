import SchubertSandwich.RealAlgebraicSets.Roadmaps.EnclosingSamplingHeight
import SchubertSandwich.RealAlgebraicSets.Roadmaps.IsolatedPolarSampling
import SchubertSandwich.RealAlgebraicSets.Roadmaps.NormalizedSamplingParameter
import SchubertSandwich.PolynomialSystems.Roadmaps.SamplingPolarSimplicity

/-! # Simple polar samples at isolated points -/

namespace RealAlgebraicSets

open PolynomialSystems MvPolynomial

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] {k : ℕ}

/-- The diagonal part of the normalized pencil. -/
noncomputable def diagonalEnclosingHeight (k d : ℕ) (a b M : K) :
    MvPolynomial (Fin (k + 1)) K :=
  C a * (∑ i : Fin (k + 1), X i ^ d) + C b * (∑ i : Fin k, X i.succ ^ 2) - C M

omit [IsRealClosed K] in
/-- Substituting the inverse parameter normalizes the enclosing equation
by its positive infinitesimal leading coefficient. -/
theorem map_polarPencil_normalizedParameter
    (p : MvPolynomial (Fin (k + 1)) K) (a b M : K) (d : ℕ) :
    let f := infinitesimalFieldConstant K
    let η := (boundedInfinitesimalParameter K).val
    let g := Polynomial.eval₂RingHom f (normalizedSamplingParameter K)
    MvPolynomial.map g (polarPencil p a b M d) =
      C η⁻¹ * infinitesimalSamplingDeformation p (diagonalEnclosingHeight k d a b M) := by
  dsimp only
  let f := infinitesimalFieldConstant K
  let η := (boundedInfinitesimalParameter K).val
  let g := Polynomial.eval₂RingHom f (normalizedSamplingParameter K)
  have hη := (boundedInfinitesimalParameter_pos K).ne'
  have hC : g.comp Polynomial.C = f := by
    ext x
    simp [g]
  have hX : g Polynomial.X = (1 - η) / η := Polynomial.eval₂_X f _
  have hmap : MvPolynomial.map g (MvPolynomial.map Polynomial.C p) = MvPolynomial.map f p := by
    rw [MvPolynomial.map_map, hC]
  have hgC (t : K) : g (Polynomial.C t) = f t := Polynomial.eval₂_C f _
  let H := MvPolynomial.map f (diagonalEnclosingHeight k d a b M)
  let U := MvPolynomial.map f p
  have hfirst : MvPolynomial.map g (polarPencil p a b M d) = H + C ((1 - η) / η) * U := by
    simp only [polarPencil, polarPencilLower, U, H, diagonalEnclosingHeight,
      map_add, map_sub, map_mul, map_sum, map_C, map_pow, map_X, hgC, hX, hmap]
    ring
  have hp : (C η⁻¹ : MvPolynomial (Fin (k + 1)) (InfinitesimalField K)) * C (1 - η) =
      C ((1 - η) / η) := by
    rw [← map_mul, div_eq_mul_inv, mul_comm]
  have hh : (C η⁻¹ : MvPolynomial (Fin (k + 1)) (InfinitesimalField K)) * C η = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hη, map_one]
  change (MvPolynomial.map g) _ = C η⁻¹ * (C (1 - η) * U + C η * H)
  rw [hfirst, mul_add, ← mul_assoc, hp, ← mul_assoc, hh, one_mul]
  exact add_comm _ _

end RealAlgebraicSets
