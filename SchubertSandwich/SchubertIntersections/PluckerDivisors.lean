import SchubertSandwich.SchubertIntersections.PluckerTriangular
import SchubertSandwich.SchubertIntersections.CellDecomposition

/-! # The flag locus defined by a Plücker coordinate

Upper change of frame preserves vanishing, so the normalized coordinate defines a
locus of flags. Its membership test is the same determinant in every invertible frame.
-/

namespace SchubertIntersections

open FlagVarieties Matrix

/-- Two invertible frames of the same flag differ by an invertible upper triangular matrix. -/
theorem exists_upperUnits_mul_of_matrixFlag_eq {K : Type*} [CommRing K] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) K) (hA : IsUnit A.det) (hB : IsUnit B.det)
    (heq : matrixFlag A hA = matrixFlag B hB) :
    ∃ b : UpperUnits n K, A * b.val.val = B := by
  let g := Matrix.GeneralLinearGroup.mk'' A hA
  let h := Matrix.GeneralLinearGroup.mk'' B hB
  have hg : g.val = A := rfl
  have hh : h.val = B := rfl
  have hup : (g⁻¹ * h).val.IsUpperTriangular := by
    have ht := (matrixFlag_eq_iff A B hA hB).mp heq
    simpa only [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_inv, hg, hh]
      using ht
  let b : UpperUnits n K := ⟨g⁻¹ * h, hup⟩
  refine ⟨b, ?_⟩
  change (g * (g⁻¹ * h)).val = h.val
  exact congrArg (fun a : Matrix.GeneralLinearGroup (Fin n) K => a.val)
    (by simp only [mul_inv_cancel_left])

/-- Equal flags have the same vanishing condition for any fundamental Plücker coordinate. -/
theorem pluckerCoordinate_zero_iff_of_flag_eq {K : Type*} [Field K] {n : ℕ}
    (w : Equiv.Perm (Fin n)) (cut : Fin (n - 1)) (A B : Matrix (Fin n) (Fin n) K)
    (hA : IsUnit A.det) (hB : IsUnit B.det) (heq : matrixFlag A hA = matrixFlag B hB) :
    pluckerCoordinate w (pluckerCutColumns cut) A = 0 ↔
      pluckerCoordinate w (pluckerCutColumns cut) B = 0 := by
  obtain ⟨b, hmul⟩ := exists_upperUnits_mul_of_matrixFlag_eq A B hA hB heq
  have hz := pluckerCoordinate_upperUnit_zero_iff w cut A b
  rw [hmul] at hz
  exact hz.symm

/-- The flags whose selected initial column minor vanishes in an invertible frame. -/
def pluckerDivisor {K : Type*} [Field K] {n : ℕ} (w : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) : Set (CoordinateFlag K n) :=
  {P | ∃ (A : Matrix (Fin n) (Fin n) K) (hA : IsUnit A.det),
    matrixFlag A hA = P ∧ pluckerCoordinate w (pluckerCutColumns cut) A = 0}

/-- Every invertible frame tests membership in the Plücker vanishing locus. -/
theorem matrixFlag_mem_pluckerDivisor_iff {K : Type*} [Field K] {n : ℕ}
    (w : Equiv.Perm (Fin n)) (cut : Fin (n - 1)) (A : Matrix (Fin n) (Fin n) K)
    (hA : IsUnit A.det) :
    matrixFlag A hA ∈ pluckerDivisor w cut ↔
      pluckerCoordinate w (pluckerCutColumns cut) A = 0 := by
  constructor
  · rintro ⟨B, hB, heq, hz⟩
    exact (pluckerCoordinate_zero_iff_of_flag_eq w cut B A hB hA heq).mp hz
  · intro hz
    exact ⟨A, hA, rfl, hz⟩

/-- The normalized affine cell lies in the complement of its Plücker vanishing locus. -/
theorem cellFlag_not_mem_pluckerDivisor {K : Type*} [Field K] {n : ℕ}
    (w : Equiv.Perm (Fin n)) (cut : Fin (n - 1)) (x : CellIndex w → K) :
    cellFlag w x ∉ pluckerDivisor w cut := by
  change matrixFlag (cellMatrix w x) _ ∉ pluckerDivisor w cut
  rw [matrixFlag_mem_pluckerDivisor_iff, pluckerCoordinate_cellMatrix]
  exact one_ne_zero

end SchubertIntersections
