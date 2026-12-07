import SchubertSandwich.CompactIncidence.Frobenius
import SchubertSandwich.CompactIncidence.BranchMarker

/-! # Squared-distance interpretation of the branch marker

The entrywise squared-distance definition agrees exactly with the Frobenius norm square.
Unitary targets therefore have a dimension-dependent global bound.
-/

namespace CompactIncidence

open scoped Matrix.Norms.Frobenius

/-- The entrywise identity distance is precisely the squared Frobenius distance. -/
theorem squaredIdentityDistance_eq_norm_sq {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) :
    squaredIdentityDistance G = ‖G - 1‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_normSq]
  rfl

end CompactIncidence
