import SchubertSandwich.SchubertIntersections.FramedIntersections
import SchubertSandwich.SchubertIntersections.PrincipalGoodParameters

/-! # The complete generic-intersection coefficient specification

The coefficient is zero off balanced degree. In balanced degree, every fixed first frame
has a nonempty principal polynomial open of finite flag intersections of that size.
The ordinary indices w₀u,w₀v,w are the opposite-Schubert conventions; the customary
identification with the cohomological structure constant is recorded in documentation only.
-/

namespace SchubertIntersections

open Schubert.FinPermutation

/-- The Schubert coefficient satisfies its complete generic-intersection definition. -/
theorem schubertCoefficient_spec (n : ℕ) (u v w : Equiv.Perm (Fin n)) :
    (length w ≠ length u + length v → schubertCoefficient u v w = 0) ∧
    ∀ (_hbalanced : length w = length u + length v)
      (ρ : Matrix.GeneralLinearGroup (Fin n) ℂ),
      ∃ p : MvPolynomial (MatrixPairIndex n) ℂ, p ≠ 0 ∧
        (∃ gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ,
          MvPolynomial.aeval (matrixPairEntries (gh.1.val, gh.2.val)) p ≠ 0) ∧
        ∀ gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ,
          MvPolynomial.aeval (matrixPairEntries (gh.1.val, gh.2.val)) p ≠ 0 →
          (framedSchubertIntersectionSet (u.trans Fin.revPerm) (v.trans Fin.revPerm)
            w ρ gh).Finite ∧
          Nat.card (framedSchubertIntersectionSet (u.trans Fin.revPerm) (v.trans Fin.revPerm)
            w ρ gh) = schubertCoefficient u v w := by
  refine ⟨schubertCoefficient_of_not_balanced u v w, ?_⟩
  intro hbalanced ρ
  obtain ⟨p, hp, hspec⟩ := schubertCoefficient_framed_count u v w hbalanced ρ
  obtain ⟨gh, hgh⟩ := (isPathConnected_polynomialParameterOpen hp).nonempty
  exact ⟨p, hp, ⟨gh, hgh⟩, hspec⟩

end SchubertIntersections
