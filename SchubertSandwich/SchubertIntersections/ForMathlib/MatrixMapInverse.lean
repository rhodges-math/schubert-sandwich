import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! # Ring maps preserve inverses of matrices with unit determinant -/

namespace Matrix

/-- A coefficient ring homomorphism preserves the inverse of an invertible finite matrix. -/
theorem map_nonsing_inv_of_isUnit_det {R S : Type*} [CommRing R] [CommRing S]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : R →+* S) (M : Matrix ι ι R)
    (hM : IsUnit M.det) : (M⁻¹).map f = (M.map f)⁻¹ := by
  have hmap : IsUnit (M.map f).det := by
    have hdet : f M.det = (M.map f).det := RingHom.map_det f M
    rw [← hdet]
    exact hM.map f
  have hprod : M.map f * (M⁻¹).map f = 1 := by
    rw [← Matrix.map_mul (f := f), Matrix.mul_nonsing_inv _ hM]
    exact Matrix.map_one f f.map_zero f.map_one
  calc
    (M⁻¹).map f = (M.map f)⁻¹ * (M.map f * (M⁻¹).map f) := by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hmap, Matrix.one_mul]
    _ = (M.map f)⁻¹ := by rw [hprod, Matrix.mul_one]

end Matrix
