import SchubertSandwich.FlagVarieties.Schubert.SpringerCells
import SchubertSandwich.CompactIncidence.Embedding
import SchubertSandwich.FlagVarieties.Schubert.BorelAbsorption
import SchubertSandwich.FlagVarieties.TypeA.Permutations.CanonicalWords
import Mathlib.Tactic.FinCases

/-! # The disk rotation as a signed Bruhat representative

The scalar two-dimensional factorization survives adjacent block insertion.
Its residual is an invertible upper triangular matrix.
-/

noncomputable section

namespace CompactIncidence

open Schubert.FinPermutation SchubertIntersections RationalRotations
open scoped Classical

/-- Inserting the signed two-dimensional Bruhat block gives its neutral algebraic producer. -/
theorem blockEmbed_simpleBruhat {n : ℕ} (a : Fin (n - 1)) (t : ℂ) :
    blockEmbed (adjacentEmbedding a) !![t, -1; 1, 0] =
      simpleBruhatMatrix (adjacentPositionOfIndex a) t := by
  have hblock : (!![t, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.transvection 0 1 (t - 1) * Matrix.transvection 1 0 1 *
        Matrix.transvection 0 1 (-1) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single]
    ring
  rw [hblock, blockEmbed_mul, blockEmbed_mul, blockEmbed_transvection,
    blockEmbed_transvection, blockEmbed_transvection]
  rfl

/-- The embedded upper block in the scalar disk-rotation factorization. -/
def diskBruhatResidualMatrix {n : ℕ} (a : Fin (n - 1)) (z : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  blockEmbed (adjacentEmbedding a)
    !![rotationBlock z 1 0, rotationBlock z 0 0; 0, (rotationBlock z 1 0)⁻¹]

/-- The nonzero disk rotation has the prescribed adjacent Bruhat factorization. -/
theorem diskRotation_bruhat_factor {n : ℕ} (a : Fin (n - 1)) {z : ℂ} (hz : z ≠ 0) :
    diskRotation a z = simpleBruhatMatrix (adjacentPositionOfIndex a) (bruhatParameter z) *
      diskBruhatResidualMatrix a z := by
  rw [diskRotation, rotationBlock_factorization hz, blockEmbed_mul, blockEmbed_simpleBruhat]
  rfl

/-- The scalar upper block remains upper triangular after adjacent insertion. -/
theorem diskBruhatResidualMatrix_upper {n : ℕ} (a : Fin (n - 1)) (z : ℂ) :
    (diskBruhatResidualMatrix a z).IsUpperTriangular := by
  intro i j hji
  change j.val < i.val at hji
  rw [diskBruhatResidualMatrix, blockEmbed_adjacent_apply]
  by_cases hactive : (i.val = a.val ∨ i.val = a.val + 1) ∧
      (j.val = a.val ∨ j.val = a.val + 1)
  · rw [ite_eq_left hactive]
    have hi : i.val ≠ a.val := by omega
    have hj : j.val = a.val := by omega
    simp [hi, hj]
  · rw [ite_eq_right hactive, ite_eq_right]
    exact fun h => (ne_of_gt hji) (congrArg Fin.val h)

/-- The unitary disk rotation regarded as an invertible complex matrix. -/
def diskRotationUnit {n : ℕ} (a : Fin (n - 1)) (z : ℂ) :
    Matrix.GeneralLinearGroup (Fin n) ℂ :=
  Unitary.toUnits ⟨diskRotation a z, diskRotation_mem_unitaryGroup a z⟩

/-- Forgetting invertibility returns the adjacent rotation. -/
@[simp] theorem coe_diskRotationUnit {n : ℕ} (a : Fin (n - 1)) (z : ℂ) :
    (diskRotationUnit a z).val = diskRotation a z := rfl

/-- The invertible residual defined from the signed and unitary factors. -/
def diskBruhatResidualUnit {n : ℕ} (a : Fin (n - 1)) (z : ℂ) :
    Matrix.GeneralLinearGroup (Fin n) ℂ :=
  (simpleBruhatUnit (adjacentPositionOfIndex a) (bruhatParameter z))⁻¹ * diskRotationUnit a z

/-- The group residual has the concrete embedded scalar upper-block matrix. -/
theorem coe_diskBruhatResidualUnit {n : ℕ} (a : Fin (n - 1)) {z : ℂ} (hz : z ≠ 0) :
    (diskBruhatResidualUnit a z).val = diskBruhatResidualMatrix a z := by
  let g := simpleBruhatUnit (adjacentPositionOfIndex a) (bruhatParameter z)
  have hinverse : g⁻¹.val * g.val = 1 := g.inv_val
  change g⁻¹.val * diskRotation a z = diskBruhatResidualMatrix a z
  rw [diskRotation_bruhat_factor a hz]
  change g⁻¹.val * (g.val * diskBruhatResidualMatrix a z) = _
  rw [← Matrix.mul_assoc, hinverse, Matrix.one_mul]

/-- The residual as an upper triangular invertible factor. -/
def diskBruhatResidual {n : ℕ} (a : Fin (n - 1)) (z : ℂ) (hz : z ≠ 0) :
    UpperUnits n ℂ :=
  ⟨diskBruhatResidualUnit a z, by
    change (diskBruhatResidualUnit a z).val.IsUpperTriangular
    rw [coe_diskBruhatResidualUnit a hz]
    exact diskBruhatResidualMatrix_upper a z⟩

/-- The disk rotation factors into the neutral signed unit and an upper invertible unit. -/
theorem diskRotationUnit_factor {n : ℕ} (a : Fin (n - 1)) {z : ℂ} (hz : z ≠ 0) :
    diskRotationUnit a z =
      simpleBruhatUnit (adjacentPositionOfIndex a) (bruhatParameter z) *
        (diskBruhatResidual a z hz).val := by
  simp only [diskBruhatResidual, diskBruhatResidualUnit, mul_inv_cancel_left]

/-- A nonzero adjacent disk rotation belongs to its simple Bruhat double cell. -/
theorem diskRotation_mem_borelDoubleCell {n : ℕ} (a : Fin (n - 1)) {z : ℂ} (hz : z ≠ 0) :
    diskRotation a z ∈ borelDoubleCell (adjacentTransposition (adjacentPositionOfIndex a)) := by
  have hone : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ borelDoubleCell (Equiv.refl (Fin n)) := by
    refine ⟨⟨1, Matrix.blockTriangular_one⟩, ⟨1, Matrix.blockTriangular_one⟩,
      fun _ => 1, ?_⟩
    simp only [Units.val_one, monomialMatrix_one, Matrix.mul_one]
  have hsimple := borelDoubleCell_mul_simple hone (adjacentPositionOfIndex a)
    (adjacentPositionOfIndex a).left_lt_right (bruhatParameter z)
  have hperm : rightAdjacentSwap (Equiv.refl (Fin n)) (adjacentPositionOfIndex a) =
      adjacentTransposition (adjacentPositionOfIndex a) := by
    ext i
    rfl
  rw [hperm, Matrix.one_mul] at hsimple
  have hrotation := borelDoubleCell_mul_upper hsimple (diskBruhatResidual a z hz)
  rw [diskRotation_bruhat_factor a hz]
  simpa only [diskBruhatResidual, coe_diskBruhatResidualUnit a hz] using hrotation

end CompactIncidence
