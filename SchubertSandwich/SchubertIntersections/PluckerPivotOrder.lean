import SchubertSandwich.SchubertIntersections.PluckerMinorRanks
import SchubertSandwich.SchubertIntersections.PluckerDivisors

/-! # Bruhat order forced by a pivot chart

The selected pivot minor is nonzero for every frame in that chart. A larger
southwest rank of the pivot permutation would make the same minor vanish in the
cell's upper triangular frame. Thus any cell meeting the chart lies above its pivot.
-/

namespace SchubertIntersections

open FlagVarieties Matrix Schubert Schubert.FinPermutation

attribute [local irreducible] matrixFlag cellFlag

/-- Each initial selected minor is nonzero on its pivot big cell. -/
theorem pluckerCutCoordinate_ne_zero {K : Type*} [Field K] {n : ℕ}
    (v : Equiv.Perm (Fin n)) (cut : Fin (n - 1))
    (M : Matrix (Fin n) (Fin n) K) (hM : IsUnit M.det)
    (hP : InBigCell v (matrixFlag M hM)) :
    pluckerCoordinate v (pluckerCutColumns cut) M ≠ 0 := by
  have hone : pluckerCoordinate v (pluckerCutColumns cut) (bigCellMatrix hP) = 1 := by
    obtain ⟨L, hL, heq⟩ := bigCellMatrix_eq_perm_mul hP
    rw [heq]
    exact pluckerCoordinate_perm_lower v (pluckerCutColumns cut) L hL
  have heq : matrixFlag M hM =
      matrixFlag (bigCellMatrix hP) (isUnit_det_bigCellMatrix hP) :=
    (matrixFlag_bigCellMatrix hP).symm
  have hz := pluckerCoordinate_zero_iff_of_flag_eq v cut M (bigCellMatrix hP)
    hM (isUnit_det_bigCellMatrix hP) heq
  intro hzero
  exact one_ne_zero (hone.symm.trans (hz.mp hzero))

private theorem bruhatRank_at_last {n : ℕ} (w : Equiv.Perm (Fin n)) (p q : Fin n)
    (hp : p.val + 1 = n) :
    bruhatRank w p q = (Finset.univ.filter fun i : Fin n => q ≤ i).card := by
  have hlast (i : Fin n) : i ≤ p := by
    change i.val ≤ p.val
    have := i.isLt
    omega
  change (Finset.univ.filter fun i : Fin n => i ≤ p ∧ q ≤ w i).card = _
  simp only [hlast, true_and]
  apply Finset.card_bij (fun i _ => w i)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · intro i _ j _ hij
    exact w.injective hij
  · intro i hi
    refine ⟨w.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, w.apply_symm_apply i⟩
    simpa only [w.apply_symm_apply] using (Finset.mem_filter.mp hi).2

/-- A cell meeting a permutation's pivot chart is above that permutation in Bruhat order. -/
theorem bruhatLE_of_cellFlag_inBigCell {K : Type*} [Field K] {n : ℕ}
    (v w : Equiv.Perm (Fin n)) (x : CellIndex w → K)
    (hP : InBigCell v (cellFlag w x)) : StrongBruhatLE v w := by
  intro p q
  by_cases hp : p.val + 1 = n
  · rw [bruhatRank_at_last v p q hp, bruhatRank_at_last w p q hp]
  · have hpN : p.val + 1 ≤ n := by have := p.isLt; omega
    let cut : Fin (n - 1) := ⟨p.val, by omega⟩
    let J := pluckerCutColumns cut
    have hn : pluckerCoordinate v J (cellMatrix w x) ≠ 0 := by
      apply pluckerCutCoordinate_ne_zero v cut (cellMatrix w x)
        (cellMatrix_isUnit_det w x)
      unfold cellFlag at hP
      exact hP
    by_contra hle
    have hlt : bruhatRank w p q < bruhatRank v p q := lt_of_not_ge hle
    have hrows : (Finset.univ.filter fun i : Fin (p.val + 1) => q ≤ v (J i)).card =
        bruhatRank v p q := by
      exact pluckerInitial_card_above v p q hpN
    have hcols : (Finset.univ.filter fun i : Fin (p.val + 1) => q ≤ w (J i)).card =
        bruhatRank w p q := by
      exact pluckerInitial_card_above w p q hpN
    have hzero : ((cellUpper w x).submatrix (fun i => v (J i)) (fun i => w (J i))).det = 0 := by
      apply pluckerMinor_upper_eq_zero_of_rank_lt _ (cellUpper_isUpperTriangular w x)
        (fun i => v (J i)) (fun i => w (J i)) q
      rw [hrows, hcols]
      exact hlt
    apply hn
    have hm : (cellMatrix w x).submatrix (fun i => v (J i)) J =
        (cellUpper w x).submatrix (fun i => v (J i)) (fun i => w (J i)) := by
      ext i j
      rw [cellMatrix_eq_upper_perm]
      exact mul_permMatrix_apply (cellUpper w x) w _ _
    change ((cellMatrix w x).submatrix (fun i => v (J i)) J).det = 0
    rw [hm]
    exact hzero

end SchubertIntersections
