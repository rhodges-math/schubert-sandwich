import SchubertSandwich.SchubertIntersections.SchubertEvaluation
import SchubertSandwich.SchubertIntersections.CellMinors
import SchubertSandwich.SchubertIntersections.RankBounds

/-!
# Schubert orbit closures satisfy their rank bounds

Every normalized cell has determinant-one minors on its selected permutation
pivots. The oversized minors proved to vanish on the Schubert pullback
therefore force the cell's rank matrix below that of the Schubert permutation.

## Main results

* `cellFlag_bruhatLE_of_mem_schubertSet` gives the rank comparison.
* `schubertSet_subset_rankBoundSet` applies it to every Schubert point.
* `cellFlag_mem_schubertSet` includes the open affine cell in its orbit closure.
-/

noncomputable section

namespace SchubertIntersections

open AlgebraicGeometry CategoryTheory FlagVarieties Schubert

/-- A cell flag on the Schubert orbit closure has no larger southwest rank. -/
theorem cellFlag_bruhatLE_of_mem_schubertSet {n : ℕ} (v w : Equiv.Perm (Fin n))
    (x : CellIndex v → ℂ) (h : cellFlag v x ∈ schubertSet w) :
    FinPermutation.StrongBruhatLE v w := by
  intro p q
  by_contra hle
  have ht : FinPermutation.bruhatRank w p q + 1 ≤ FinPermutation.bruhatRank v p q :=
    Nat.succ_le_of_lt (lt_of_not_ge hle)
  obtain ⟨I, J, hI, hJ, hdet⟩ := exists_cellMatrix_southwest_minor v x p q ht
  let g := Matrix.GeneralLinearGroup.mk'' (cellMatrix v x) (cellMatrix_isUnit_det v x)
  have hflag : matrixFlag (g : Matrix (Fin n) (Fin n) ℂ)
      ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit) ∈ schubertSet w := h
  have hzero := schubert_minor_eq_zero w g hflag hI hJ
  change ((cellMatrix v x).submatrix I J).det = 0 at hzero
  rw [hdet] at hzero
  exact one_ne_zero hzero

/-- Every complex Schubert flag satisfies the corresponding closed rank bounds. -/
theorem schubertSet_subset_rankBoundSet {n : ℕ} (w : Equiv.Perm (Fin n)) :
    schubertSet w ⊆ rankBoundSet w := by
  intro P hP
  obtain ⟨v, x, hx⟩ := exists_cellFlag_eq P
  rw [← hx] at hP ⊢
  exact (cellFlag_mem_rankBoundSet_iff v w x).mpr
    (cellFlag_bruhatLE_of_mem_schubertSet v w x hP)

/-- Every Schubert point has affine cell coordinates below its Schubert permutation. -/
theorem exists_cellFlag_eq_of_mem_schubertSet {n : ℕ} (w : Equiv.Perm (Fin n))
    {P : CoordinateFlag ℂ n} (hP : P ∈ schubertSet w) :
    ∃ (v : Equiv.Perm (Fin n)) (x : CellIndex v → ℂ),
      FinPermutation.StrongBruhatLE v w ∧ cellFlag v x = P :=
  exists_cellFlag_eq_of_mem_rankBoundSet w (schubertSet_subset_rankBoundSet w hP)

/-- The affine cell complex points lie on the Schubert orbit closure over the coefficient ring. -/
theorem cellFlag_point_mem_schubert {R : Type} [CommRing R] [Algebra R ℂ] {n : ℕ}
    (w : Equiv.Perm (Fin n)) (x : CellIndex w → ℂ) :
    FlagScheme.ofRingFlag R (cellFlag w x) (IsLocalRing.closedPoint ℂ) ∈
      (schubertVariety R n w).support := by
  obtain ⟨b, hbdet, hb, hgb, hflag⟩ := cellFlag_eq_upper_perm w x
  let k := borelPointOfMatrix R b hbdet hb
  have hpoint : Spec.map (CommRingCat.ofHom k.toRingHom) ≫ schubertOrbitMap R n w =
      FlagScheme.ofRingFlag R (cellFlag w x) := by
    rw [schubertOrbitMap_point]
    have heq : (borelMatrix R n).map k * permMatrix (A := ℂ) n w =
        b * (w.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℂ) := by
      change (borelMatrix R n).map (borelPointOfMatrix R b hbdet hb) *
        permMatrix (A := ℂ) n w = _
      rw [borelMatrix_map_borelPointOfMatrix]
      rfl
    exact congrArg (FlagScheme.ofRingFlag R)
      ((matrixFlag_congr' heq).trans hflag.symm)
  have hmem := (schubertOrbitMap R n w).range_subset_ker_support
    (show schubertOrbitMap R n w
      (Spec.map (CommRingCat.ofHom k.toRingHom) (IsLocalRing.closedPoint ℂ)) ∈
        Set.range (schubertOrbitMap R n w) from ⟨_, rfl⟩)
  have hp := congrArg (fun f : Spec (CommRingCat.of ℂ) ⟶ FlagScheme R n =>
    f (IsLocalRing.closedPoint ℂ)) hpoint
  change schubertOrbitMap R n w
    (Spec.map (CommRingCat.ofHom k.toRingHom) (IsLocalRing.closedPoint ℂ)) = _ at hp
  change FlagScheme.ofRingFlag R (cellFlag w x) (IsLocalRing.closedPoint ℂ) ∈
    (schubertOrbitMap R n w).ker.support
  rwa [hp] at hmem

/-- The affine cell lies on the complex Schubert orbit closure. -/
theorem cellFlag_mem_schubertSet {n : ℕ} (w : Equiv.Perm (Fin n)) (x : CellIndex w → ℂ) :
    cellFlag w x ∈ schubertSet w :=
  cellFlag_point_mem_schubert (R := ℂ) w x

end SchubertIntersections
