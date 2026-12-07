import SchubertSandwich.SchubertIntersections.PluckerRootFactor
import SchubertSandwich.SchubertIntersections.CellNormalForm
import SchubertSandwich.SchubertIntersections.SchubertRankContainment
import SchubertSandwich.SchubertIntersections.PluckerBoundaryFlags

/-! # Bruhat positions in the transverse affine family

The zero parameter gives the boundary cell. A unit parameter gives the exchanged
Bruhat cell, since the cell's upper factor multiplies the elementary root factorization.
Over the complex numbers the entire family therefore lies in that Schubert closure.
-/

namespace SchubertIntersections

open FlagVarieties Matrix AlgebraicGeometry
open scoped Topology

/-- At parameter zero the transverse flag is the original affine cell flag. -/
theorem pluckerBoundaryFlag_zero {R : Type*} [CommRing R] {n : ℕ}
    (y : Equiv.Perm (Fin n)) (p q : Fin n) (hpq : p < q) (x : CellIndex y → R) :
    pluckerBoundaryFlag y p q hpq x (0 : R) = cellFlag y x := by
  apply matrixFlag_congr'
  simp only [pluckerBoundaryFrame, Matrix.transvection_zero, mul_one]

/-- A unit transverse parameter has the exchanged Bruhat position over any coefficient ring. -/
theorem pluckerBoundaryFlag_mem_cell_of_isUnit {R : Type*} [CommRing R] {n : ℕ}
    (y : Equiv.Perm (Fin n)) (p q : Fin n) (hpq : p < q) (hy : y p < y q)
    (x : CellIndex y → R) {t : R} (ht : IsUnit t) :
    pluckerBoundaryFlag y p q hpq x t ∈
      Set.range (cellFlag (R := R) (y * Equiv.swap p q)) := by
  let w := y * Equiv.swap p q
  let a : Matrix (Fin n) (Fin n) R :=
    cellUpper y x * Matrix.transvection (y p) (y q) (Ring.inverse t)
  have ha : a.IsUpperTriangular :=
    (cellUpper_isUpperTriangular y x).mul
      (pluckerTransvection_isUpperTriangular _ _ hy _)
  have had : IsUnit a.det := by
    simp only [a, Matrix.det_mul,
      Matrix.det_of_isUpperTriangular (cellUpper_isUpperTriangular y x),
      cellUpper_diag, Finset.prod_const_one,
      Matrix.det_transvection_of_ne (y p) (y q) (ne_of_lt hy), one_mul]
    exact isUnit_one
  have hgd : IsUnit (a * permMatrix (A := R) n w).det := by
    rw [Matrix.det_mul]
    exact had.mul (isUnit_det_permMatrix n w)
  have hrd := pluckerRootRight_isUnit_det p q (ne_of_lt hpq) ht
  have hru := pluckerRootRight_isUpperTriangular p q hpq t
  have hprod : IsUnit ((a * permMatrix (A := R) n w) * pluckerRootRight p q t).det := by
    simpa only [Matrix.det_mul] using hgd.mul hrd
  have hfactor : pluckerBoundaryFrame y p q x t =
      (a * permMatrix n w) * pluckerRootRight p q t := by
    calc
      pluckerBoundaryFrame y p q x t = cellUpper y x * pluckerRootCurve y p q t := by
        simp only [pluckerBoundaryFrame, cellMatrix_eq_upper_perm, Matrix.mul_assoc]
        congr 1
        ext i j
        have hperm (r c : Fin n) :
            (y.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) R) r c =
              if r = y c then 1 else 0 := permMatrix_apply n y r c
        by_cases hj : j = p
        · subst j
          rw [Matrix.mul_transvection_apply_same]
          by_cases hi : i = y q
          · subst i
            simp only [pluckerRootCurve, Matrix.transvection_mul_apply_same,
              hperm, permMatrix_apply, y.injective.eq_iff, (ne_of_gt hpq), ite_false,
              ite_true, mul_one, zero_add]
          · rw [pluckerRootCurve, Matrix.transvection_mul_apply_of_ne _ _ _ _ hi]
            simp only [hperm, permMatrix_apply, hi, ite_false, mul_zero, add_zero]
        · rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ hj]
          by_cases hi : i = y q
          · subst i
            rw [pluckerRootCurve, Matrix.transvection_mul_apply_same]
            simp only [hperm, permMatrix_apply, y.injective.eq_iff, Ne.symm hj,
              ite_false, mul_zero, add_zero]
          · exact (Matrix.transvection_mul_apply_of_ne _ _ _ _ hi _ _).symm
      _ = (a * permMatrix n w) * pluckerRootRight p q t := by
        rw [pluckerRootCurve_factor y p q (ne_of_lt hpq) ht]
        simp only [a, w, Matrix.mul_assoc]
  have heq : pluckerBoundaryFlag y p q hpq x t =
      matrixFlag (a * permMatrix (A := R) n w) hgd := by
    apply (matrixFlag_congr' hfactor).trans
    exact matrixFlag_mul_of_upper _ _ hgd hprod hrd hru
  obtain ⟨z, hz, _⟩ := exists_cellFlag_eq_matrixFlag_upper_perm w ha had (hgb := hgd)
  exact ⟨z, hz.trans heq.symm⟩

/-- The transverse complex frame varies continuously in the cell coordinates and parameter. -/
theorem continuous_pluckerBoundaryFrame {n : ℕ} (y : Equiv.Perm (Fin n)) (p q : Fin n) :
    Continuous (fun z : (CellIndex y → ℂ) × ℂ => pluckerBoundaryFrame y p q z.1 z.2) := by
  have hcell := (continuous_cellMatrix y).comp
    (continuous_fst : Continuous (Prod.fst : (CellIndex y → ℂ) × ℂ → _))
  have ht : Continuous (fun z : (CellIndex y → ℂ) × ℂ => Matrix.transvection q p z.2) := by
    apply continuous_matrix
    intro i j
    simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    split_ifs <;> fun_prop
  exact hcell.matrix_mul ht

/-- The transverse complex flags vary continuously on their full affine parameter space. -/
theorem continuous_pluckerBoundaryFlag {n : ℕ} (y : Equiv.Perm (Fin n)) (p q : Fin n)
    (hpq : p < q) :
    Continuous (fun z : (CellIndex y → ℂ) × ℂ => pluckerBoundaryFlag y p q hpq z.1 z.2) :=
  continuous_matrixFlag_of_continuous _ (continuous_pluckerBoundaryFrame y p q) _

attribute [local irreducible] pluckerBoundaryFlag

/-- The transverse complex family lies in the Schubert orbit closure over the coefficient ring. -/
theorem pluckerBoundaryPoint_mem_schubert {R : Type} [CommRing R] [Algebra R ℂ]
    {n : ℕ} (y : Equiv.Perm (Fin n))
    (p q : Fin n) (hpq : p < q) (hy : y p < y q) (x : CellIndex y → ℂ) (t : ℂ) :
    FlagScheme.ofRingFlag R (pluckerBoundaryFlag y p q hpq x t) (IsLocalRing.closedPoint ℂ) ∈
      (schubertVariety R n (y * Equiv.swap p q)).support := by
  let S : Set (CoordinateFlag ℂ n) :=
    {P | FlagScheme.ofRingFlag R P (IsLocalRing.closedPoint ℂ) ∈
      (schubertVariety R n (y * Equiv.swap p q)).support}
  change pluckerBoundaryFlag y p q hpq x t ∈ S
  have hnonzero : ∀ z : ℂ, z ≠ 0 →
      pluckerBoundaryFlag y p q hpq x z ∈ S := by
    intro z hz
    obtain ⟨a, ha⟩ := pluckerBoundaryFlag_mem_cell_of_isUnit y p q hpq hy x
      (isUnit_iff_ne_zero.mpr hz)
    exact ha ▸ cellFlag_point_mem_schubert (R := R) _ a
  by_cases ht : t = 0
  · subst t
    have hpair : Continuous (fun z : ℂ => (x, z)) :=
      continuous_const.prodMk continuous_id
    have hc : Continuous (fun z : ℂ => pluckerBoundaryFlag y p q hpq x z) :=
      (continuous_pluckerBoundaryFlag y p q hpq).comp hpair
    have hlim : Filter.Tendsto (fun z : ℂ => pluckerBoundaryFlag y p q hpq x z)
        (𝓝[≠] (0 : ℂ)) (𝓝 (pluckerBoundaryFlag y p q hpq x (0 : ℂ))) :=
      hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hclosed : IsClosed S := isClosed_preimage_flagScheme
      (schubertVariety R n (y * Equiv.swap p q)).support.isClosed
    apply hclosed.mem_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hnonzero z (by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hz)
  · exact hnonzero t ht

/-- The transverse complex family lies in the complex Schubert closure of its nonzero cell. -/
theorem pluckerBoundaryFlag_mem_schubertSet {n : ℕ} (y : Equiv.Perm (Fin n))
    (p q : Fin n) (hpq : p < q) (hy : y p < y q) (x : CellIndex y → ℂ) (t : ℂ) :
    pluckerBoundaryFlag y p q hpq x t ∈ schubertSet (y * Equiv.swap p q) :=
  pluckerBoundaryPoint_mem_schubert (R := ℂ) y p q hpq hy x t

end SchubertIntersections
