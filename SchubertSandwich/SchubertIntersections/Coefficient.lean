import SchubertSandwich.SchubertIntersections.GenericCount
import SchubertSandwich.FlagVarieties.TypeA.Permutations.BalancedWordLengths

/-!
# Schubert coefficients defined by the proved generic intersection count

Balanced indices correspond to the ordinary cells `w₀u`, `w₀v`,
and `w`. The coefficient is their genuine generic intersection count. Outside
the balanced degree condition it is zero.

In the cohomological presentation, `c^w_{u,v}` is the coefficient of `σ_w` in
`σ_u σ_v` in `H*(Fl(n), ℤ)`, with Schubert polynomials giving the representatives
in Borel's presentation. The Schubert classes indexed by `a` and `w₀a` are
dual under the intersection pairing, which gives the generic intersection
interpretation of the structure constants.
-/

noncomputable section

namespace SchubertIntersections

open FlagVarieties Schubert Schubert.FinPermutation

/-- The Schubert coefficient, using the generic-intersection definition in balanced degree. -/
def schubertCoefficient {n : ℕ} (u v w : Equiv.Perm (Fin n)) : ℕ :=
  if h : length w = length u + length v then
    genericIntersectionCount (u.trans Fin.revPerm) (v.trans Fin.revPerm) w
      (balanced_schubertCell_lengths u v w h)
  else 0

/-- In balanced degree the coefficient is the proved ordinary-cell generic count. -/
theorem schubertCoefficient_of_balanced {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : length w = length u + length v) :
    schubertCoefficient u v w =
      genericIntersectionCount (u.trans Fin.revPerm) (v.trans Fin.revPerm) w
        (balanced_schubertCell_lengths u v w hbalanced) := by
  simp only [schubertCoefficient, dite_eq_left hbalanced]

/-- Outside balanced degree the Schubert coefficient is zero. -/
theorem schubertCoefficient_of_not_balanced {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : length w ≠ length u + length v) : schubertCoefficient u v w = 0 := by
  simp only [schubertCoefficient, dite_eq_right hbalanced]

/-- Every nonexceptional ordinary-cell intersection computes the Schubert coefficient. -/
theorem schubertIntersectionSet.card_coefficient {n : ℕ}
    (u v w : Equiv.Perm (Fin n)) (hbalanced : length w = length u + length v)
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hgood : gh ∉ exceptionalParameters (u.trans Fin.revPerm) (v.trans Fin.revPerm) w
      (balanced_schubertCell_lengths u v w hbalanced)) :
    Nat.card (schubertIntersectionSet (u.trans Fin.revPerm) (v.trans Fin.revPerm) w gh) =
      schubertCoefficient u v w := by
  rw [schubertCoefficient_of_balanced u v w hbalanced]
  exact schubertIntersectionSet.card_generic _ _ _ _ gh hgood

/-- A concrete nonzero polynomial certifies finite intersections of the coefficient size. -/
theorem schubertCoefficient_genericIntersection {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : length w = length u + length v) :
    ∃ p : MvPolynomial (MatrixPairIndex n) ℂ, p ≠ 0 ∧
      ∀ gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ,
        MvPolynomial.aeval (matrixPairEntries (gh.1.val, gh.2.val)) p ≠ 0 →
          (schubertIntersectionSet (u.trans Fin.revPerm) (v.trans Fin.revPerm) w gh).Finite ∧
          Nat.card (schubertIntersectionSet (u.trans Fin.revPerm) (v.trans Fin.revPerm) w gh) =
            schubertCoefficient u v w := by
  obtain ⟨p, hp, hspec⟩ := genericIntersectionCount_spec (u.trans Fin.revPerm)
    (v.trans Fin.revPerm) w (balanced_schubertCell_lengths u v w hbalanced)
  refine ⟨p, hp, fun gh hgh => ?_⟩
  have h := hspec gh hgh
  refine ⟨h.1, ?_⟩
  rw [schubertCoefficient_of_balanced u v w hbalanced]
  exact h.2.1

end SchubertIntersections
