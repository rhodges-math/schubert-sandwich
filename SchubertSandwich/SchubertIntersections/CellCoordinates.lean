import SchubertSandwich.SchubertIntersections.MatrixFlagContinuity
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Matrix.Normed

/-!
# Normalized coordinates of a Bruhat cell

Each inversion `(c,d)` of a permutation supplies the entry in row `w d`,
column `c` of its normalized echelon representative. The representative is
both a permutation times a lower unitriangular matrix and an upper
unitriangular matrix times the permutation.

## Main definitions

* `CellIndex` indexes coordinates by the inversions of the permutation.
* `cellLower` is the lower unitriangular factor of the normalized representative.
* `cellMatrix` is the normalized echelon matrix, and `cellFlag` its coordinate flag.

## Main results

* `card_cellIndex` identifies the affine dimension with Coxeter length.
* `cellMatrix_eq_upper_perm` places the representative in its Borel orbit.
* `cellFlag_injective` proves uniqueness of its inversion coordinates.
* `continuous_cellFlag` gives continuity of the complex affine parametrization.
-/

noncomputable section

namespace SchubertIntersections

open FlagVarieties Schubert
open scoped Matrix.Norms.Frobenius

universe u

/-- The inversion pairs supplying the affine coordinates of a Bruhat cell. -/
abbrev CellIndex {n : ℕ} (w : Equiv.Perm (Fin n)) :=
  ↥(FinPermutation.inversionSet w)

/-- The number of affine coordinates is the Coxeter length of the permutation. -/
theorem card_cellIndex {n : ℕ} (w : Equiv.Perm (Fin n)) :
    Fintype.card (CellIndex w) = FinPermutation.length w := by
  rw [Fintype.card_coe]
  rfl

/-- The lower unitriangular factor with the inversion coordinates in their prescribed positions. -/
def cellLower {R : Type u} [CommRing R] {n : ℕ} (w : Equiv.Perm (Fin n))
    (x : CellIndex w → R) : Matrix (Fin n) (Fin n) R :=
  fun r c => if r = c then 1 else
    if h : (c, r) ∈ FinPermutation.inversionSet w then x ⟨(c, r), h⟩ else 0

/-- The diagonal entries of the lower cell factor are one. -/
theorem cellLower_diag {R : Type u} [CommRing R] {n : ℕ} (w : Equiv.Perm (Fin n))
    (x : CellIndex w → R) (i : Fin n) : cellLower w x i i = 1 := by
  simp only [cellLower, ite_true]

/-- Each inversion coordinate is the corresponding entry of the lower factor. -/
theorem cellLower_coordinate {R : Type u} [CommRing R] {n : ℕ} (w : Equiv.Perm (Fin n))
    (x : CellIndex w → R) (p : CellIndex w) :
    cellLower w x p.val.2 p.val.1 = x p := by
  have hp := (FinPermutation.mem_inversionSet_iff w _ _).mp p.prop
  simp only [cellLower, hp.1.ne', ite_false, dite_eq_left p.prop]

/-- The normalized lower factor is lower unitriangular. -/
theorem cellLower_isLowerUnitriangular {R : Type u} [CommRing R] {n : ℕ}
    (w : Equiv.Perm (Fin n)) (x : CellIndex w → R) : IsLowerUnitriangular (cellLower w x) := by
  refine ⟨?_, cellLower_diag w x⟩
  intro r c h
  have hrc : r < c := OrderDual.toDual_lt_toDual.mp h
  have hn : (c, r) ∉ FinPermutation.inversionSet w := fun hp =>
    (not_lt_of_gt hrc) ((FinPermutation.mem_inversionSet_iff w _ _).mp hp).1
  simp only [cellLower, hrc.ne, ite_false, dite_eq_right hn]

/-- The upper unitriangular factor obtained by permuting the lower factor's rows and columns. -/
def cellUpper {R : Type u} [CommRing R] {n : ℕ} (w : Equiv.Perm (Fin n))
    (x : CellIndex w → R) : Matrix (Fin n) (Fin n) R :=
  (cellLower w x).submatrix w.symm w.symm

/-- The diagonal entries of the upper cell factor are one. -/
theorem cellUpper_diag {R : Type u} [CommRing R] {n : ℕ} (w : Equiv.Perm (Fin n))
    (x : CellIndex w → R) (i : Fin n) : cellUpper w x i i = 1 :=
  cellLower_diag w x _

/-- The permuted factor is upper triangular because inversion entries lie above its diagonal. -/
theorem cellUpper_isUpperTriangular {R : Type u} [CommRing R] {n : ℕ}
    (w : Equiv.Perm (Fin n)) (x : CellIndex w → R) : (cellUpper w x).IsUpperTriangular := by
  intro r c h
  change c < r at h
  have hne : w.symm r ≠ w.symm c := fun heq => h.ne' (w.symm.injective heq)
  have hn : (w.symm c, w.symm r) ∉ FinPermutation.inversionSet w := by
    intro hp
    have hp' := ((FinPermutation.mem_inversionSet_iff w _ _).mp hp).2
    simp only [Equiv.apply_symm_apply] at hp'
    exact (not_lt_of_gt h) hp'
  simp only [cellUpper, Matrix.submatrix_apply, cellLower, hne, ite_false, dite_eq_right hn]

/-- The normalized echelon representative with permutation frame `P_w e_j = e_(w j)`. -/
def cellMatrix {R : Type u} [CommRing R] {n : ℕ} (w : Equiv.Perm (Fin n))
    (x : CellIndex w → R) : Matrix (Fin n) (Fin n) R :=
  (w.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) R) * cellLower w x

/-- Reading the prescribed inversion entry recovers the affine coordinate. -/
theorem cellMatrix_coordinate {R : Type u} [CommRing R] {n : ℕ}
    (w : Equiv.Perm (Fin n)) (x : CellIndex w → R) (p : CellIndex w) :
    cellMatrix w x (w p.val.2) p.val.1 = x p := by
  simp only [cellMatrix, PEquiv.toMatrix_toPEquiv_mul, Matrix.submatrix_apply, id_eq,
    Equiv.symm_apply_apply, cellLower_coordinate]

/-- The entry at each permutation pivot is one. -/
theorem cellMatrix_pivot {R : Type u} [CommRing R] {n : ℕ}
    (w : Equiv.Perm (Fin n)) (x : CellIndex w → R) (c : Fin n) :
    cellMatrix w x (w c) c = 1 := by
  simp only [cellMatrix, PEquiv.toMatrix_toPEquiv_mul, Matrix.submatrix_apply, id_eq,
    Equiv.symm_apply_apply, cellLower_diag]

/-- Earlier pivot rows have zero entries in every later column. -/
theorem cellMatrix_before {R : Type u} [CommRing R] {n : ℕ}
    (w : Equiv.Perm (Fin n)) (x : CellIndex w → R) {r c : Fin n} (hrc : r < c) :
    cellMatrix w x (w r) c = 0 := by
  simp only [cellMatrix, PEquiv.toMatrix_toPEquiv_mul, Matrix.submatrix_apply, id_eq,
    Equiv.symm_apply_apply]
  exact (cellLower_isLowerUnitriangular w x).1 (OrderDual.toDual_lt_toDual.mpr hrc)

/-- A normalized echelon representative lies in the upper-triangular orbit of its permutation. -/
theorem cellMatrix_eq_upper_perm {R : Type u} [CommRing R] {n : ℕ}
    (w : Equiv.Perm (Fin n)) (x : CellIndex w → R) :
    cellMatrix w x = cellUpper w x *
      (w.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) R) := by
  ext r c
  simp only [cellMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv,
    cellUpper, Matrix.submatrix_apply, id_eq, Equiv.symm_symm, Equiv.symm_apply_apply]

/-- Every normalized cell matrix has unit determinant. -/
theorem cellMatrix_isUnit_det {R : Type u} [CommRing R] {n : ℕ}
    (w : Equiv.Perm (Fin n)) (x : CellIndex w → R) : IsUnit (cellMatrix w x).det :=
  isUnit_det_perm_mul w (cellLower_isLowerUnitriangular w x)

/-- Cell lower factors commute with coefficient ring homomorphisms. -/
theorem map_cellLower {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (w : Equiv.Perm (Fin n)) (x : CellIndex w → R) (f : R →+* S) :
    (cellLower w x).map f = cellLower w (fun p => f (x p)) := by
  ext r c
  simp only [Matrix.map_apply]
  by_cases hrc : r = c
  · simp only [cellLower, hrc, ite_true, map_one]
  · by_cases hinv : (c, r) ∈ FinPermutation.inversionSet w
    · simp only [cellLower, hrc, ite_false, dite_eq_left hinv]
    · simp only [cellLower, hrc, ite_false, dite_eq_right hinv, map_zero]

/-- Normalized cell representatives commute with coefficient ring homomorphisms. -/
theorem map_cellMatrix {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (w : Equiv.Perm (Fin n)) (x : CellIndex w → R) (f : R →+* S) :
    (cellMatrix w x).map f = cellMatrix w (fun p => f (x p)) := by
  have hp : ((w.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) R).map f) =
      (w.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) S) := by
    ext i j
    simp only [Matrix.map_apply, PEquiv.toMatrix_apply]
    split_ifs <;> simp only [map_one, map_zero]
  rw [cellMatrix, Matrix.map_mul (f := f), hp, map_cellLower]
  rfl

/-- The complete coordinate flag of a normalized cell representative. -/
def cellFlag {R : Type u} [CommRing R] {n : ℕ} (w : Equiv.Perm (Fin n))
    (x : CellIndex w → R) : CoordinateFlag R n :=
  matrixFlag (cellMatrix w x) (cellMatrix_isUnit_det w x)

/-- Each normalized cell flag lies in its permutation's pivot big cell. -/
theorem cellFlag_inBigCell {R : Type u} [CommRing R] {n : ℕ}
    (w : Equiv.Perm (Fin n)) (x : CellIndex w → R) : InBigCell w (cellFlag w x) :=
  inBigCell_matrixFlag_perm_mul w (cellLower_isLowerUnitriangular w x)

/-- The normalized cell flag uniquely determines every inversion coordinate. -/
theorem cellFlag_injective {R : Type u} [CommRing R] {n : ℕ} (w : Equiv.Perm (Fin n)) :
    Function.Injective (cellFlag (R := R) w) := by
  intro x y h
  have hlower := perm_mul_eq_of_matrixFlag_eq w
    (cellLower_isLowerUnitriangular w x) (cellLower_isLowerUnitriangular w y) h
  funext p
  simpa only [cellLower_coordinate] using congrArg
    (fun M : Matrix (Fin n) (Fin n) R => M p.val.2 p.val.1) hlower

/-- The entries of a complex cell matrix depend continuously on its affine coordinates. -/
theorem continuous_cellMatrix {n : ℕ} (w : Equiv.Perm (Fin n)) :
    Continuous (cellMatrix (R := ℂ) w) := by
  have hlower : Continuous (cellLower (R := ℂ) w) := by
    apply continuous_matrix
    intro r c
    by_cases hrc : r = c
    · simp only [cellLower, hrc, ite_true]
      exact continuous_const
    · by_cases hinv : (c, r) ∈ FinPermutation.inversionSet w
      · simpa only [cellLower, hrc, ite_false, dite_eq_left hinv] using
          (continuous_apply (⟨(c, r), hinv⟩ : CellIndex w))
      · simp only [cellLower, hrc, ite_false, dite_eq_right hinv]
        exact continuous_const
  exact continuous_const.mul hlower

/-- The normalized complex cell flag is a continuous function of its affine coordinates. -/
theorem continuous_cellFlag {n : ℕ} (w : Equiv.Perm (Fin n)) :
    Continuous (cellFlag (R := ℂ) w) :=
  continuous_matrixFlag_of_continuous _ (continuous_cellMatrix w) (cellMatrix_isUnit_det w)

private def cellEntryInsertion {n : ℕ} (r c : Fin n) :
    ℂ →L[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  (Matrix.singleLinearMap ℂ r c).toContinuousLinearMap

/-- The lower cell matrix is complex smooth to every differentiation order. -/
theorem contDiff_cellLower {n : ℕ} (w : Equiv.Perm (Fin n)) (k : WithTop ℕ∞) :
    ContDiff ℂ k (fun x : CellIndex w → ℂ => cellLower w x) := by
  have heq : (fun x : CellIndex w → ℂ => cellLower w x) =
      fun x => ∑ r : Fin n, ∑ c : Fin n, cellEntryInsertion r c (cellLower w x r c) :=
    funext (fun x => Matrix.matrix_eq_sum_single (cellLower w x))
  rw [heq]
  apply ContDiff.sum
  intro r _
  apply ContDiff.sum
  intro c _
  apply (cellEntryInsertion r c).contDiff.comp
  unfold cellLower
  split_ifs <;> fun_prop

/-- The lower cell matrix is complex analytic at every point of its affine coordinate space. -/
theorem analyticAt_cellLower {n : ℕ} (w : Equiv.Perm (Fin n)) (x : CellIndex w → ℂ) :
    AnalyticAt ℂ (fun z : CellIndex w → ℂ => cellLower w z) x := by
  have heq : (fun z : CellIndex w → ℂ => cellLower w z) =
      fun z => ∑ r : Fin n, ∑ c : Fin n, cellEntryInsertion r c (cellLower w z r c) :=
    funext (fun z => Matrix.matrix_eq_sum_single (cellLower w z))
  rw [heq]
  apply Finset.analyticAt_fun_sum
  intro r _
  apply Finset.analyticAt_fun_sum
  intro c _
  have hs : AnalyticAt ℂ (fun z : CellIndex w → ℂ => cellLower w z r c) x := by
    unfold cellLower
    split_ifs
    · exact analyticAt_const
    · exact (ContinuousLinearMap.proj _ : (CellIndex w → ℂ) →L[ℂ] ℂ).analyticAt x
    · exact analyticAt_const
  exact ((cellEntryInsertion r c).analyticAt _).comp hs

end SchubertIntersections
