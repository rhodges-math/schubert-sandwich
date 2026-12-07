import SchubertSandwich.CompactIncidence.DiskWord
import SchubertSandwich.CompactIncidence.BruhatFactorization
import SchubertSandwich.SchubertIntersections.SpringerFlagCells

/-! # Last-letter induction for nonzero disk words

A reduced prefix ends at an ascent. Its next nonzero rotation belongs to the
simple Bruhat double cell, so the ascending multiplication rule places the
whole product in the next cell.
-/

noncomputable section

namespace CompactIncidence

open FlagVarieties SchubertIntersections Schubert.FinPermutation
open scoped Classical Pointwise

/-- A nonzero reduced disk word lies in the Bruhat double cell of its word permutation. -/
theorem diskWord_mem_borelDoubleCell {n m : ℕ} (a : Fin m → Fin (n - 1))
    (z : Fin m → ℂ)
    (hred : (applyRightAdjacentWord
      (List.ofFn fun i => adjacentPositionOfIndex (a i)) (Equiv.refl (Fin n))).length = m)
    (hz : ∀ i, z i ≠ 0) :
    diskWord a z ∈ borelDoubleCell (applyRightAdjacentWord
      (List.ofFn fun i => adjacentPositionOfIndex (a i)) (Equiv.refl (Fin n))) := by
  induction m with
  | zero =>
    simp only [List.ofFn_zero, applyRightAdjacentWord_nil, diskWord_nil]
    refine ⟨⟨1, Matrix.blockTriangular_one⟩, ⟨1, Matrix.blockTriangular_one⟩,
      fun _ => 1, ?_⟩
    simp only [Units.val_one, monomialMatrix_one, Matrix.mul_one]
  | succ m ih =>
    let initialWord : List (AdjacentPosition n) :=
      List.ofFn fun i : Fin m => adjacentPositionOfIndex (a i.castSucc)
    let last := adjacentPositionOfIndex (a (Fin.last m))
    have hword : List.ofFn (fun i => adjacentPositionOfIndex (a i)) = initialWord ++ [last] := by
      simpa only [List.concat_eq_append] using
        (List.ofFn_succ' (fun i => adjacentPositionOfIndex (a i)))
    have hlistred : (applyRightAdjacentWord (initialWord ++ [last])
        (Equiv.refl (Fin n))).length = (initialWord ++ [last]).length := by
      rw [← hword, List.length_ofFn]
      exact hred
    obtain ⟨hp, ha⟩ := reduced_append_prefix_and_ascent initialWord last hlistred
    have hprefix := ih (fun i => a i.castSucc) (fun i => z i.castSucc)
      (by simpa only [initialWord, List.length_ofFn] using hp) (fun i => hz i.castSucc)
    have hrotation : diskRotation (a (Fin.last m)) (z (Fin.last m)) ∈
        borelDoubleCell (adjacentTransposition last) :=
      diskRotation_mem_borelDoubleCell _ (hz (Fin.last m))
    have hproduct : diskWord (fun i => a i.castSucc) (fun i => z i.castSucc) *
        diskRotation (a (Fin.last m)) (z (Fin.last m)) ∈
        borelDoubleCell (K := ℂ) (applyRightAdjacentWord initialWord (Equiv.refl (Fin n))) *
          borelDoubleCell (adjacentTransposition last) :=
      ⟨_, hprefix, _, hrotation, rfl⟩
    rw [springer_mul_ascent _ last ha] at hproduct
    rw [hword, applyRightAdjacentWord_append, applyRightAdjacentWord_cons,
      applyRightAdjacentWord_nil, diskWord_snoc]
    exact hproduct

/-- Positive-radius reduced disk words represent flags in their ordinary open Schubert cell. -/
theorem diskWordFlag_mem_cell {n m : ℕ} (a : Fin m → Fin (n - 1)) (z : Fin m → ℂ)
    (hred : (applyRightAdjacentWord
      (List.ofFn fun i => adjacentPositionOfIndex (a i)) (Equiv.refl (Fin n))).length = m)
    (hz : ∀ i, z i ≠ 0) :
    diskWordFlag a z ∈ Set.range (cellFlag (R := ℂ) (applyRightAdjacentWord
      (List.ofFn fun i => adjacentPositionOfIndex (a i)) (Equiv.refl (Fin n)))) :=
  borelDoubleCell_flag _ _ ((Matrix.isUnit_iff_isUnit_det _).mp (diskWordUnit a z).isUnit)
    (diskWord_mem_borelDoubleCell a z hred hz)

end CompactIncidence
