import SchubertSandwich.CompactIncidence.PositiveTargetChart

/-! # Coordinates and squared distance at the identity -/

namespace CompactIncidence

open scoped Matrix.Norms.Frobenius

variable {n : ℕ}

/-- The identity pair has zero target coordinates. -/
theorem targetCoords_identity :
    targetCoords ((1 : Matrix (Fin n) (Fin n) ℂ), 1) = 0 := by
  have himag : imaginaryHermitian (1 : Matrix (Fin n) (Fin n) ℂ) = 0 := by
    rw [imaginaryHermitian_eq_smul, star_one, sub_self, smul_zero]
  funext a
  simp [targetCoords, himag, hermitianCoords]

/-- The identity matrix has zero squared identity distance. -/
theorem squaredIdentityDistance_one :
    squaredIdentityDistance (1 : Matrix (Fin n) (Fin n) ℂ) = 0 := by
  simp [squaredIdentityDistance]

end CompactIncidence
