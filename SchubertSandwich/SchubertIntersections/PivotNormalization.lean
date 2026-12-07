import SchubertSandwich.SchubertIntersections.BigCellTopology
import SchubertSandwich.SchubertIntersections.CellCoordinates

/-!
# Rational formulas for normalized pivot frames

Projection to an initial column span along a permutation tail is obtained by
inverting the corresponding pivot block. These formulas identify the carried
adapted frame and prove its analytic continuity on each pivot big cell.
-/

noncomputable section

namespace SchubertIntersections

open FlagVarieties Matrix

universe u

/-- Projection to the first `j` columns using the inverse pivot block. -/
def pivotProjection {R : Type u} [CommRing R] {n : ℕ}
    (v : Equiv.Perm (Fin n)) (j : ℕ) (M : Matrix (Fin n) (Fin n) R)
    (x : Fin n → R) : Fin n → R :=
  M *ᵥ (fun c => if c.val < j then ((bigCellBlock v j M)⁻¹ *ᵥ x) c else 0)

/-- The pivot projection lies in the required initial column span. -/
theorem pivotProjection_mem {R : Type u} [CommRing R] {n : ℕ}
    (v : Equiv.Perm (Fin n)) (j : ℕ) (M : Matrix (Fin n) (Fin n) R)
    (x : Fin n → R) :
    pivotProjection v j M x ∈ (stdSpan R n j).map (Matrix.toLin' M) := by
  refine Submodule.mem_map.mpr ⟨_, ?_, rfl⟩
  apply mem_stdSpan_iff.mpr
  intro i hi
  exact ite_eq_right (not_lt_of_ge hi)

/-- The error of the pivot projection lies in the fixed permutation tail. -/
theorem sub_pivotProjection_mem_tail {R : Type u} [CommRing R] {n : ℕ}
    (v : Equiv.Perm (Fin n)) (j : ℕ) (M : Matrix (Fin n) (Fin n) R)
    (hB : IsUnit (bigCellBlock v j M).det) (x : Fin n → R) :
    x - pivotProjection v j M x ∈ tailSpan v j := by
  have hx : bigCellBlock v j M *ᵥ ((bigCellBlock v j M)⁻¹ *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hB, Matrix.one_mulVec]
  apply mem_tailSpan_iff.mpr
  intro i hi
  apply sub_eq_zero.mpr
  rw [← congrFun hx (v i)]
  change (bigCellBlock v j M *ᵥ ((bigCellBlock v j M)⁻¹ *ᵥ x)) (v i) =
    (M *ᵥ (fun c => if c.val < j then ((bigCellBlock v j M)⁻¹ *ᵥ x) c else 0)) (v i)
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hc : c.val < j
  · simp only [bigCellBlock, Matrix.of_apply, hc, ite_true]
  · have hic : v i ≠ v c := fun heq => (not_lt_of_ge (Nat.le_of_not_gt hc))
      (v.injective heq ▸ hi)
    simp only [bigCellBlock, Matrix.of_apply, hc, ite_false,
      Pi.single_eq_of_ne hic, zero_mul, mul_zero]

/-- The inverse-block formula is the carried projection onto the initial column span. -/
theorem pivotProjection_eq_projection {R : Type u} [CommRing R] {n : ℕ}
    (v : Equiv.Perm (Fin n)) (j : ℕ) (M : Matrix (Fin n) (Fin n) R)
    (hB : IsUnit (bigCellBlock v j M).det) (x : Fin n → R) :
    pivotProjection v j M x = ((stdSpan R n j).map (Matrix.toLin' M)).projection
      (tailSpan v j) ((isCompl_map_stdSpan_iff v j M).mpr hB) x := by
  have hzero := (Submodule.projection_apply_eq_zero_iff
    ((isCompl_map_stdSpan_iff v j M).mpr hB)).mpr
      (sub_pivotProjection_mem_tail v j M hB x)
  rw [map_sub, Submodule.projection_apply_of_mem_left _ (pivotProjection_mem v j M x)]
    at hzero
  exact (sub_eq_zero.mp hzero).symm

/-- The pivot-block rational formula for every column of a normalized representative. -/
def pivotNormalizedMatrix {R : Type u} [CommRing R] {n : ℕ}
    (v : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  fun r c => pivotProjection v (c.val + 1) M (Pi.single (v c) 1) r

/-- On a pivot big cell the rational formula is the existing adapted matrix. -/
theorem pivotNormalizedMatrix_eq_bigCellMatrix {R : Type u} [CommRing R] {n : ℕ}
    (v : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) R) (hM : IsUnit M.det)
    (hP : InBigCell v (matrixFlag M hM)) :
    pivotNormalizedMatrix v M = bigCellMatrix hP := by
  ext r c
  have hB := (inBigCell_matrixFlag_iff v M hM).mp hP
    ⟨c.val + 1, by omega⟩
  have hproj := pivotProjection_eq_projection v (c.val + 1) M hB
    (Pi.single (v c) 1)
  have hstep : flagSteps (matrixFlag M hM) (c.val + 1) =
      (stdSpan R n (c.val + 1)).map (Matrix.toLin' M) := by
    rw [flagSteps]
    simp only [show c.val + 1 ≤ n by omega, dite_true]
    exact matrixFlag_step M hM _
  change pivotProjection v (c.val + 1) M (Pi.single (v c) 1) r =
    (flagSteps (matrixFlag M hM) (c.val + 1)).projection _ _ (Pi.single (v c) 1) r
  simpa only [hstep] using congrFun hproj r

/-- The rational normalized frame is continuous wherever its pivot blocks are invertible. -/
theorem continuous_pivotNormalizedMatrix {X : Type*} [TopologicalSpace X] {n : ℕ}
    (v : Equiv.Perm (Fin n)) (M : X → Matrix (Fin n) (Fin n) ℂ) (hM : Continuous M)
    (hB : ∀ x (c : Fin n), IsUnit (bigCellBlock v (c.val + 1) (M x)).det) :
    Continuous (fun x => pivotNormalizedMatrix v (M x)) := by
  apply continuous_matrix
  intro r c
  have hblock : Continuous (fun x => bigCellBlock v (c.val + 1) (M x)) :=
    (continuous_bigCellBlock v (c.val + 1)).comp hM
  have hinv : Continuous (fun x => (bigCellBlock v (c.val + 1) (M x))⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply (continuousAt_matrix_inv _ ?_).comp hblock.continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (hB x c).ne_zero
  have hvec := hinv.matrix_mulVec
    (continuous_const : Continuous (fun _ : X => (Pi.single (v c) 1 : Fin n → ℂ)))
  have hmask : Continuous (fun x k =>
      if k.val < c.val + 1 then ((bigCellBlock v (c.val + 1) (M x))⁻¹ *ᵥ
        (Pi.single (v c) 1)) k else 0) := by
    apply continuous_pi
    intro k
    by_cases hk : k.val < c.val + 1
    · simp only [hk, ite_true]
      exact (continuous_apply k).comp hvec
    · simp only [hk, ite_false]
      exact continuous_const
  exact (continuous_apply r).comp (hM.matrix_mulVec hmask)

/-- The carried adapted frame is continuous on its analytic pivot big cell. -/
theorem continuous_bigCellMatrix {n : ℕ} (v : Equiv.Perm (Fin n)) :
    Continuous (fun P : {P : CoordinateFlag ℂ n // InBigCell v P} =>
      bigCellMatrix P.prop) := by
  let S : Set (CoordinateFlag ℂ n) := {P | InBigCell v P}
  let π : Matrix.GeneralLinearGroup (Fin n) ℂ → CoordinateFlag ℂ n := fun g =>
    matrixFlag (g : Matrix (Fin n) (Fin n) ℂ)
      ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)
  have hq := (isQuotientMap_matrixFlag n).restrictPreimage_isOpen (isOpen_setOf_inBigCell v)
  apply hq.continuous_iff.mpr
  have hc : Continuous (fun g : π ⁻¹' S =>
      pivotNormalizedMatrix v (g.val : Matrix (Fin n) (Fin n) ℂ)) := by
    apply continuous_pivotNormalizedMatrix v _
      (Units.continuous_val.comp continuous_subtype_val)
    intro g c
    exact (inBigCell_matrixFlag_iff v _ _).mp g.prop ⟨c.val + 1, by omega⟩
  apply hc.congr
  intro g
  exact pivotNormalizedMatrix_eq_bigCellMatrix v _ _ g.prop

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem pivot_det_contDiffAt {n : ℕ} (M : E → Matrix (Fin n) (Fin n) ℂ)
    (k : WithTop ℕ∞) (x : E)
    (hM : ∀ i j, ContDiffAt ℂ k (fun z => M z i j) x) :
    ContDiffAt ℂ k (fun z => (M z).det) x := by
  simp only [Matrix.det_apply']
  apply ContDiffAt.sum
  intro σ _
  apply contDiffAt_const.mul
  exact contDiffAt_prod (fun i _ => hM (σ i) i)

private theorem pivot_inv_entry_contDiffAt {n : ℕ}
    (M : E → Matrix (Fin n) (Fin n) ℂ) (k : WithTop ℕ∞) (x : E)
    (hM : ∀ i j, ContDiffAt ℂ k (fun z => M z i j) x)
    (hdet : (M x).det ≠ 0) (i j : Fin n) :
    ContDiffAt ℂ k (fun z => (M z)⁻¹ i j) x := by
  have hd := pivot_det_contDiffAt M k x hM
  have ha : ContDiffAt ℂ k (fun z => (M z).adjugate i j) x := by
    simp only [Matrix.adjugate_apply]
    apply pivot_det_contDiffAt _ k x
    intro a b
    by_cases h : a = j
    · subst a
      simpa only [Matrix.updateRow_self] using
        (contDiffAt_const : ContDiffAt ℂ k
          (fun _ : E => (Pi.single i (1 : ℂ) : Fin n → ℂ) b) x)
    · simpa only [Matrix.updateRow_ne h] using hM a b
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  exact (hd.inv hdet).mul ha

/-- Each entry of the pivot-normalized frame is complex smooth wherever its pivot blocks
are invertible and the original frame entries are smooth. -/
theorem contDiffAt_pivotNormalizedMatrix_entry {n : ℕ}
    (v : Equiv.Perm (Fin n)) (M : E → Matrix (Fin n) (Fin n) ℂ)
    (k : WithTop ℕ∞) (x : E)
    (hM : ∀ i j, ContDiffAt ℂ k (fun z => M z i j) x)
    (hB : ∀ c : Fin n, IsUnit (bigCellBlock v (c.val + 1) (M x)).det)
    (r c : Fin n) :
    ContDiffAt ℂ k (fun z => pivotNormalizedMatrix v (M z) r c) x := by
  have hblock (i j : Fin n) : ContDiffAt ℂ k
      (fun z => bigCellBlock v (c.val + 1) (M z) i j) x := by
    by_cases hj : j.val < c.val + 1
    · simpa only [bigCellBlock, Matrix.of_apply, hj, ite_true] using hM i j
    · simpa only [bigCellBlock, Matrix.of_apply, hj, ite_false] using
        (contDiffAt_const : ContDiffAt ℂ k
          (fun _ : E => (Pi.single (v j) (1 : ℂ) : Fin n → ℂ) i) x)
  have hinv (i j : Fin n) := pivot_inv_entry_contDiffAt
    (fun z => bigCellBlock v (c.val + 1) (M z)) k x hblock (hB c).ne_zero i j
  simp only [pivotNormalizedMatrix, pivotProjection, Matrix.mulVec, dotProduct]
  apply ContDiffAt.sum
  intro j _
  apply (hM r j).mul
  by_cases hj : j.val < c.val + 1
  · simp only [hj, ite_true]
    apply ContDiffAt.sum
    intro a _
    exact (hinv j a).mul contDiffAt_const
  · simp only [hj, ite_false]
    exact contDiffAt_const

end Smooth

attribute [local irreducible] matrixFlag bigCellMatrix

/-- Equal flag frames have equal pivot-normalized matrices whenever that pivot chart is defined. -/
theorem pivotNormalizedMatrix_eq_of_flag_eq {R : Type u} [CommRing R] {n : ℕ}
    (v : Equiv.Perm (Fin n)) (M N : Matrix (Fin n) (Fin n) R)
    (hM : IsUnit M.det) (hN : IsUnit N.det)
    (hP : InBigCell v (matrixFlag M hM)) (hQ : InBigCell v (matrixFlag N hN))
    (hFlag : matrixFlag M hM = matrixFlag N hN) :
    pivotNormalizedMatrix v M = pivotNormalizedMatrix v N := by
  have hpoints : (⟨matrixFlag M hM, hP⟩ : {P : CoordinateFlag R n // InBigCell v P}) =
      ⟨matrixFlag N hN, hQ⟩ := Subtype.ext hFlag
  calc
    pivotNormalizedMatrix v M = bigCellMatrix hP :=
      pivotNormalizedMatrix_eq_bigCellMatrix v M hM hP
    _ = bigCellMatrix hQ :=
      congrArg (fun P : {P : CoordinateFlag R n // InBigCell v P} => bigCellMatrix P.prop)
        hpoints
    _ = pivotNormalizedMatrix v N :=
      (pivotNormalizedMatrix_eq_bigCellMatrix v N hN hQ).symm

end SchubertIntersections
