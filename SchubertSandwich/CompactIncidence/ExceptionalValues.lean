import SchubertSandwich.CompactIncidence.SchubertMap
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Critical values and source-face images

Equal-dimensional Sard removes critical values of the canonical target map.
The finite coordinate-face union is null, and differentiability makes its image null too.
-/

namespace CompactIncidence

open Set MeasureTheory
open Schubert.FinPermutation
open scoped Classical

/-- The union of all zero and one coordinate faces of the closed source cube. -/
def sourceCoordinateFaces (d : ℕ) : Set (Fin d → ℝ) :=
  {x | x ∈ Icc 0 1 ∧ ∃ i, x i = 0 ∨ x i = 1}

/-- The finite union of closed source coordinate faces is closed. -/
theorem isClosed_sourceCoordinateFaces (d : ℕ) : IsClosed (sourceCoordinateFaces d) := by
  have heq : sourceCoordinateFaces d = Icc 0 1 ∩
      ⋃ i : Fin d, {x : Fin d → ℝ | x i = 0 ∨ x i = 1} := by
    ext x
    simp only [sourceCoordinateFaces, mem_ofPred_eq, mem_inter_iff, mem_iUnion]
  rw [heq]
  apply isClosed_Icc.inter
  apply isClosed_iUnion_of_finite
  intro i
  exact (isClosed_eq (continuous_apply i) continuous_const).union
    (isClosed_eq (continuous_apply i) continuous_const)

/-- All coordinate faces of the closed source cube form a compact set. -/
theorem isCompact_sourceCoordinateFaces (d : ℕ) : IsCompact (sourceCoordinateFaces d) :=
  isCompact_Icc.of_isClosed_subset (isClosed_sourceCoordinateFaces d) fun _ hx => hx.1

/-- Every coordinate hyperplane has zero coordinate Lebesgue measure. -/
theorem volume_coordinate_hyperplane {d : ℕ} (i : Fin d) (t : ℝ) :
    volume {x : Fin d → ℝ | x i = t} = 0 := by
  rw [volume_pi]
  exact Measure.pi_hyperplane (fun _ : Fin d => (volume : Measure ℝ)) i t

/-- The finite union of source cube coordinate faces is null, including dimension zero. -/
theorem volume_sourceCoordinateFaces (d : ℕ) : volume (sourceCoordinateFaces d) = 0 := by
  have hfaces : volume (⋃ i : Fin d, {x : Fin d → ℝ | x i = 0 ∨ x i = 1}) = 0 := by
    apply measure_iUnion_null
    intro i
    rw [ofPred_or]
    exact measure_union_null (volume_coordinate_hyperplane i 0) (volume_coordinate_hyperplane i 1)
  apply measure_mono_null _ hfaces
  rintro x ⟨_, i, hi⟩
  exact mem_iUnion.mpr ⟨i, hi⟩

/-- Critical values of the balanced canonical Schubert target map. -/
def schubertCriticalValues {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : length w = length u + length v) : Set (Fin (2 * (n * n)) → ℝ) :=
  schubertCoords u v w hbalanced ''
    {x | (fderiv ℝ (schubertCoords u v w hbalanced) x).det = 0}

/-- The Schubert target map has a null set of critical values. -/
theorem volume_schubertCriticalValues {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : length w = length u + length v) :
    volume (schubertCriticalValues u v w hbalanced) = 0 := by
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun x => fderiv ℝ (schubertCoords u v w hbalanced) x)
  · intro x _
    have hdiff := (contDiff_schubertCoords 1 u v w hbalanced).differentiable (by norm_num) x
    exact hdiff.hasFDerivAt.hasFDerivWithinAt
  · intro x hx
    exact hx

/-- Values coming from polar boundaries and angular seams in the closed source cube. -/
def schubertBoundaryValues {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : length w = length u + length v) : Set (Fin (2 * (n * n)) → ℝ) :=
  schubertCoords u v w hbalanced '' sourceCoordinateFaces (2 * (n * n))

/-- Images of all coordinate faces under the Schubert coordinate map are null. -/
theorem volume_schubertBoundaryValues {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : length w = length u + length v) :
    volume (schubertBoundaryValues u v w hbalanced) = 0 := by
  apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    ((contDiff_schubertCoords 1 u v w hbalanced).differentiable (by norm_num)).differentiableOn
  exact volume_sourceCoordinateFaces _

/-- The complete critical-value and source-face exceptional target set. -/
def schubertExceptionalValues {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : length w = length u + length v) : Set (Fin (2 * (n * n)) → ℝ) :=
  schubertCriticalValues u v w hbalanced ∪ schubertBoundaryValues u v w hbalanced

/-- The union of critical values and all coordinate-face images is null. -/
theorem volume_schubertExceptionalValues {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : length w = length u + length v) :
    volume (schubertExceptionalValues u v w hbalanced) = 0 :=
  measure_union_null (volume_schubertCriticalValues u v w hbalanced)
    (volume_schubertBoundaryValues u v w hbalanced)

/-- Almost every target has only regular preimages in the strict interior of the source cube. -/
theorem ae_schubert_regular_interior {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : length w = length u + length v) :
    ∀ᵐ y ∂(volume : Measure (Fin (2 * (n * n)) → ℝ)),
      ∀ x ∈ Icc (0 : Fin (2 * (n * n)) → ℝ) 1,
        schubertCoords u v w hbalanced x = y →
          (fderiv ℝ (schubertCoords u v w hbalanced) x).det ≠ 0 ∧
            ∀ i, 0 < x i ∧ x i < 1 := by
  have hae : ∀ᵐ y ∂(volume : Measure (Fin (2 * (n * n)) → ℝ)),
      y ∉ schubertExceptionalValues u v w hbalanced := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using
      volume_schubertExceptionalValues u v w hbalanced
  filter_upwards [hae] with y hy
  intro x hcube hvalue
  constructor
  · intro hdet
    exact hy (Or.inl ⟨x, hdet, hvalue⟩)
  · intro i
    have hzero : x i ≠ 0 := by
      intro hxi
      exact hy (Or.inr ⟨x, ⟨hcube, i, Or.inl hxi⟩, hvalue⟩)
    have hone : x i ≠ 1 := by
      intro hxi
      exact hy (Or.inr ⟨x, ⟨hcube, i, Or.inr hxi⟩, hvalue⟩)
    exact ⟨lt_of_le_of_ne (hcube.1 i) hzero.symm, lt_of_le_of_ne (hcube.2 i) hone⟩

end CompactIncidence
