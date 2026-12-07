import SchubertSandwich.CompactIncidence.UnitaryTargets
import SchubertSandwich.CompactIncidence.ExceptionalValues

/-! # Null source images in the full unitary target

Right-translate a source image into the positive target coordinates. The
coordinate projection is smooth and has the same real source and target
dimension, so it sends null source sets to null coordinate sets. Averaging
those translated sections proves invariant-measure nullity on the whole
unitary pair group.
-/

noncomputable section

namespace CompactIncidence

open MeasureTheory MeasureTheory.Measure Set Schubert.FinPermutation
open scoped Classical Matrix.Norms.Frobenius

/-- The canonical incidence map with its proved unitary codomain. -/
def schubertUnitaryIncidence {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hb : length w = length u + length v) (x : Fin (2 * (n * n)) → ℝ) : UnitaryPair n :=
  (⟨(schubertIncidence u v w hb x).1, (schubertIncidence_mem_unitaryGroup u v w hb x).1⟩,
    ⟨(schubertIncidence u v w hb x).2, (schubertIncidence_mem_unitaryGroup u v w hb x).2⟩)

/-- Equality in the unitary target is equality of the two incidence matrices. -/
theorem schubertUnitaryIncidence_eq_iff {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hb : length w = length u + length v) (x : Fin (2 * (n * n)) → ℝ)
    (G : UnitaryPair n) :
    schubertUnitaryIncidence u v w hb x = G ↔
      schubertIncidence u v w hb x = (G.1.val, G.2.val) := by
  constructor
  · exact congrArg (fun H : UnitaryPair n => (H.1.val, H.2.val))
  · intro h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

/-- The canonical unitary-valued incidence map is continuous on the full polar lift. -/
theorem continuous_schubertUnitaryIncidence {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hb : length w = length u + length v) : Continuous (schubertUnitaryIncidence u v w hb) := by
  have h := (contDiff_schubertIncidence 0 u v w hb).continuous
  exact (h.fst.subtype_mk _).prodMk (h.snd.subtype_mk _)

private theorem unitaryPairMap_image_null {n : ℕ} (hn : 0 < n)
    (W : (Fin (2 * (n * n)) → ℝ) → UnitaryPair n) (hWc : Continuous W)
    (hW : ContDiff ℝ 1 (fun x => ((W x).1.val, (W x).2.val)))
    (μ : Measure (UnitaryPair n)) [SFinite μ] [IsMulLeftInvariant μ]
    {s : Set (Fin (2 * (n * n)) → ℝ)} (hs : IsCompact s) (hnull : volume s = 0) :
    μ (W '' s) = 0 := by
  have himage := hs.image hWc
  apply measure_zero_of_positiveUnitaryChart_ae hn μ himage.isClosed.measurableSet
  intro G
  let f : (Fin (2 * (n * n)) → ℝ) → Fin (2 * (n * n)) → ℝ :=
    fun x => targetCoords ((W x).1.val * (G.1⁻¹).val,
      (W x).2.val * (G.2⁻¹).val)
  have hf : ContDiff ℝ 1 f :=
    (contDiff_targetCoords 1).comp
      ((contDiff_matrix_mul hW.fst contDiff_const).prodMk
        (contDiff_matrix_mul hW.snd contDiff_const))
  have hzero : volume (f '' s) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (hf.differentiable (by norm_num)).differentiableOn hnull
  have hae : ∀ᵐ y ∂volume, y ∉ f '' s := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hzero
  have hsub := (ae_restrict_iff_subtype (isOpen_targetBox n).measurableSet).mp
    (ae_restrict_of_ae (s := targetBox n) hae)
  filter_upwards [hsub] with y hy
  rintro ⟨x, hx, heq⟩
  apply hy
  refine ⟨x, hx, ?_⟩
  have hcancel : W x * G⁻¹ = positiveUnitaryChart hn y := by
    rw [heq, mul_inv_cancel_right]
  have hmatrix := congrArg (fun H : UnitaryPair n => (H.1.val, H.2.val)) hcancel
  change ((W x).1.val * (G.1⁻¹).val,
    (W x).2.val * (G.2⁻¹).val) = positiveTargetChart y.val at hmatrix
  change targetCoords _ = y.val
  rw [hmatrix, targetCoords_positiveTargetChart]

/-- Every compact null source set has a null image under the incidence map
in the entire unitary target. -/
theorem schubertUnitaryIncidence.image_null {n : ℕ} (hn : 0 < n)
    (u v w : Equiv.Perm (Fin n)) (hb : length w = length u + length v)
    (μ : Measure (UnitaryPair n)) [SFinite μ] [IsMulLeftInvariant μ]
    {s : Set (Fin (2 * (n * n)) → ℝ)} (hs : IsCompact s) (hnull : volume s = 0) :
    μ (schubertUnitaryIncidence u v w hb '' s) = 0 :=
  unitaryPairMap_image_null hn _ (continuous_schubertUnitaryIncidence u v w hb)
    (contDiff_schubertIncidence 1 u v w hb) μ hs hnull

/-- Images of all radial coordinate boundaries and angular seams in the full target. -/
def schubertUnitaryBoundaryValues {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hb : length w = length u + length v) : Set (UnitaryPair n) :=
  schubertUnitaryIncidence u v w hb '' sourceCoordinateFaces (2 * (n * n))

/-- The full unitary target sees a null set of radial-boundary and torus-seam images. -/
theorem measure_schubertUnitaryBoundaryValues {n : ℕ} (hn : 0 < n)
    (u v w : Equiv.Perm (Fin n)) (hb : length w = length u + length v)
    (μ : Measure (UnitaryPair n)) [SFinite μ] [IsMulLeftInvariant μ] :
    μ (schubertUnitaryBoundaryValues u v w hb) = 0 :=
  schubertUnitaryIncidence.image_null hn u v w hb μ
    (isCompact_sourceCoordinateFaces _) (volume_sourceCoordinateFaces _)

end CompactIncidence
