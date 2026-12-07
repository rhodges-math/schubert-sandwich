import SchubertSandwich.CompactIncidence.DiskWordRecovery
import SchubertSandwich.CompactIncidence.DiskWordBruhat
import SchubertSandwich.CompactIncidence.MatrixSmoothness
import SchubertSandwich.SchubertIntersections.WordCellBijection

/-!
# Disk words and their open Schubert cells

Successive upper-factor absorption gives coverage by closed disks.
Last-letter flag recovery proves uniqueness on punctured open disks.
-/

noncomputable section

namespace CompactIncidence

open FlagVarieties Schubert Schubert.FinPermutation SchubertIntersections
open scoped Classical

/-- The affine word parameters obtained by absorption starting at the identity frame. -/
def diskWordAffineParameters {n m : ℕ} (a : Fin m → Fin (n - 1)) (z : Fin m → ℂˣ) :
    Fin m → ℂ :=
  (diskWordBruhatData a ⟨1, Matrix.blockTriangular_one⟩ z).1

/-- Absorbing an nonzero disk word preserves its coordinate flag. -/
theorem diskWordFlag_eq_affineFlag {n m : ℕ} (a : Fin m → Fin (n - 1))
    (z : Fin m → ℂˣ) :
    diskWordFlag a (fun i => (z i).val) =
      simpleBruhatWordFlag (fun i => adjacentPositionOfIndex (a i))
        (diskWordAffineParameters a z) := by
  let b : UpperUnits n ℂ := ⟨1, Matrix.blockTriangular_one⟩
  let q := (diskWordBruhatData a b z).1
  let D := (diskWordBruhatData a b z).2
  let S := simpleBruhatWord (fun i => adjacentPositionOfIndex (a i)) q
  have hg : diskWordUnit a (fun i => (z i).val) = S * D.val := by
    simpa only [b, one_mul] using diskWordBruhatData_identity a b z
  have hm : diskWord a (fun i => (z i).val) = S.val * D.val.val :=
    congrArg (fun g : Matrix.GeneralLinearGroup (Fin n) ℂ => g.val) hg
  have hprod : IsUnit (S.val * D.val.val).det := by
    rw [← hm]
    exact (Matrix.isUnit_iff_isUnit_det _).mp (diskWordUnit a (fun i => (z i).val)).isUnit
  calc
    diskWordFlag a (fun i => (z i).val) = matrixFlag (S.val * D.val.val) hprod :=
      matrixFlag_congr' hm
    _ = simpleBruhatWordFlag (fun i => adjacentPositionOfIndex (a i))
        (diskWordAffineParameters a z) :=
      matrixFlag_mul_of_upper _ _ ((Matrix.isUnit_iff_isUnit_det _).mp S.isUnit)
        hprod ((Matrix.isUnit_iff_isUnit_det _).mp D.val.isUnit) D.prop

/-- Disk words are injective on their punctured open disks when the word is reduced. -/
theorem diskWordFlag_injective_on_open {n m : ℕ} (a : Fin m → Fin (n - 1))
    (hred : (applyRightAdjacentWord
      (List.ofFn (fun i => adjacentPositionOfIndex (a i))) (Equiv.refl (Fin n))).length = m) :
    Set.InjOn (fun z : Fin m → ℂˣ => diskWordFlag a (fun i => (z i).val))
      {z | ∀ i, ‖(z i).val‖ < 1} := by
  intro s hs t ht hflag
  have heq : (fun i => (s i).val) = (fun i => (t i).val) :=
    diskWordFlag_inj_by_recovery m a hred
      (fun i => ⟨Units.ne_zero (s i), hs i⟩)
      (fun i => ⟨Units.ne_zero (t i), ht i⟩) hflag
  funext i
  exact Units.ext (congrFun heq i)

/-- Every open-cell flag is attained by an nonzero word with all disk radii at most one. -/
theorem exists_closed_diskWordFlag_eq_cellFlag {n m : ℕ} (a : Fin m → Fin (n - 1))
    (hred : (applyRightAdjacentWord
      (List.ofFn (fun i => adjacentPositionOfIndex (a i))) (Equiv.refl (Fin n))).length = m)
    (x : CellIndex (applyRightAdjacentWord
      (List.ofFn (fun i => adjacentPositionOfIndex (a i))) (Equiv.refl (Fin n))) → ℂ) :
    ∃ z : Fin m → ℂˣ, (∀ i, ‖(z i).val‖ ≤ 1) ∧
      diskWordFlag a (fun i => (z i).val) =
        cellFlag (applyRightAdjacentWord
          (List.ofFn (fun i => adjacentPositionOfIndex (a i))) (Equiv.refl (Fin n))) x := by
  obtain ⟨t, ht, _⟩ := simpleBruhatWordFlag.exists_unique_cell
    (fun i => adjacentPositionOfIndex (a i)) hred x
  obtain ⟨z, hz, hparameters⟩ :=
    diskWordBruhatData_surjective a ⟨1, Matrix.blockTriangular_one⟩ t
  refine ⟨z, hz, ?_⟩
  rw [diskWordFlag_eq_affineFlag]
  change simpleBruhatWordFlag (fun i => adjacentPositionOfIndex (a i))
    (diskWordBruhatData a ⟨1, Matrix.blockTriangular_one⟩ z).1 = _
  rw [hparameters]
  exact ht

/-- Canonical word flags uniquely determine every punctured open-disk parameter. -/
theorem canonical_diskWordFlag_eq_imp_eq {n : ℕ} (w : Equiv.Perm (Fin n))
    {z t : Fin (canonicalReducedWord w).length → ℂ}
    (hz : ∀ i, z i ≠ 0 ∧ ‖z i‖ < 1) (ht : ∀ i, t i ≠ 0 ∧ ‖t i‖ < 1)
    (hflag : diskWordFlag (canonicalReducedWord w).get z =
      diskWordFlag (canonicalReducedWord w).get t) : z = t := by
  let s : Fin (canonicalReducedWord w).length → ℂˣ := fun i => Units.mk0 (z i) (hz i).1
  let q : Fin (canonicalReducedWord w).length → ℂˣ := fun i => Units.mk0 (t i) (ht i).1
  have hs : ∀ i, ‖(s i).val‖ < 1 := fun i => (hz i).2
  have hq : ∀ i, ‖(q i).val‖ < 1 := fun i => (ht i).2
  have hflags : diskWordFlag (canonicalReducedWord w).get (fun i => (s i).val) =
      diskWordFlag (canonicalReducedWord w).get (fun i => (q i).val) := hflag
  have heq := diskWordFlag_injective_on_open (canonicalReducedWord w).get
    (canonicalReducedWord_ofFn_reduced w) hs hq hflags
  funext i
  exact congrArg (fun a : ℂˣ => a.val) (congrFun heq i)
end CompactIncidence
