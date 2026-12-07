import SchubertSandwich.CompactIncidence.IncidenceMap
import SchubertSandwich.CompactIncidence.TargetCoordinates
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Incidence coordinates and the branch marker

The target map records the imaginary Hermitian parts of the two incidence matrices.
The branch marker is the sum of their squared Frobenius distances from the identity.
-/

noncomputable section

namespace CompactIncidence

/-- Squared Frobenius distance from the identity, expressed entry by entry. -/
def squaredIdentityDistance {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (G i j - (1 : Matrix (Fin n) (Fin n) ℂ) i j)

/-- Squared distance from the identity is nonnegative. -/
theorem squaredIdentityDistance_nonneg {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ squaredIdentityDistance G :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

/-- The pole-free real-coordinate incidence map. -/
def incidenceCoords {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) (words : IncidenceWords n)
    (x : Fin words.dimension → ℝ) : Fin (2 * (n * n)) → ℝ :=
  targetCoords (incidenceMap ρ words x)

/-- The branch marker is the sum of both squared distances from the identity. -/
def branchMarker {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) (words : IncidenceWords n)
    (x : Fin words.dimension → ℝ) : ℝ :=
  squaredIdentityDistance (incidenceMap ρ words x).1 +
    squaredIdentityDistance (incidenceMap ρ words x).2

end CompactIncidence
