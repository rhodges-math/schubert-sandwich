import SchubertSandwich.CompactIncidence.UnitaryIncidence
import SchubertSandwich.CompactIncidence.UnitaryTangentCoordinates
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Regular fibers over almost every unitary pair

The noninjective ambient derivatives form a closed subset of the compact source
cube. In every translated positive target chart, its image lies among the
critical values of an equal-dimensional real map. Sard's theorem and the
translated-chart nullity criterion therefore remove this image globally.
-/

noncomputable section

namespace CompactIncidence

open Set MeasureTheory MeasureTheory.Measure Schubert.FinPermutation
open scoped Classical Matrix.Norms.Frobenius

/-- Source points of the closed cube where the ambient incidence derivative
fails to be injective. -/
def schubertCriticalSource {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hb : length w = length u + length v) : Set (Fin (2 * (n * n)) → ℝ) :=
  Icc 0 1 ∩ {x | ¬ Function.Injective (fderiv ℝ (schubertIncidence u v w hb) x)}

/-- Noninjectivity is closed for this continuously varying finite-dimensional derivative. -/
theorem isCompact_schubertCriticalSource {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hb : length w = length u + length v) :
    IsCompact (schubertCriticalSource u v w hb) := by
  apply isCompact_Icc.inter_right
  exact (ContinuousLinearMap.isOpen_injective.preimage
    ((contDiff_schubertIncidence 1 u v w hb).continuous_fderiv one_ne_zero)).isClosed_compl

/-- Unitary target pairs with a nonregular preimage in the closed source cube. -/
def schubertUnitaryCriticalValues {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hb : length w = length u + length v) : Set (UnitaryPair n) :=
  schubertUnitaryIncidence u v w hb '' schubertCriticalSource u v w hb

/-- The image of ambient nonregular source points is null for every invariant
s-finite measure on the full unitary target. -/
theorem measure_schubertUnitaryCriticalValues {n : ℕ} (hn : 0 < n)
    (u v w : Equiv.Perm (Fin n)) (hb : length w = length u + length v)
    (μ : Measure (UnitaryPair n)) [SFinite μ] [IsMulLeftInvariant μ] :
    μ (schubertUnitaryCriticalValues u v w hb) = 0 := by
  have hc := (isCompact_schubertCriticalSource u v w hb).image
    (continuous_schubertUnitaryIncidence u v w hb)
  apply measure_zero_of_positiveUnitaryChart_ae hn μ hc.isClosed.measurableSet
  intro G
  let P : (Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) →
      Fin (2 * (n * n)) → ℝ :=
    fun M => targetCoords (M.1 * (G.1⁻¹).val, M.2 * (G.2⁻¹).val)
  let f := P ∘ schubertIncidence u v w hb
  have hP : ContDiff ℝ 1 P :=
    (contDiff_targetCoords 1).comp
      ((contDiff_matrix_mul contDiff_fst contDiff_const).prodMk
        (contDiff_matrix_mul contDiff_snd contDiff_const))
  have hW := contDiff_schubertIncidence 1 u v w hb
  have hf : ContDiff ℝ 1 f := hP.comp hW
  have hzero : volume (f '' schubertCriticalSource u v w hb) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun x => fderiv ℝ f x)
    · intro x _
      exact (hf.differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt
    · intro x hx
      by_contra hdet
      have hinj := (LinearMap.equivOfDetNeZero (fderiv ℝ f x).toLinearMap hdet).injective
      apply hx.2
      intro a b hab
      apply hinj
      have hchain := fderiv_comp x (hP.differentiable (by norm_num) _)
        (hW.differentiable (by norm_num) x)
      change (fderiv ℝ (P ∘ schubertIncidence u v w hb) x) a =
        (fderiv ℝ (P ∘ schubertIncidence u v w hb) x) b
      rw [hchain]
      exact congrArg (fderiv ℝ P (schubertIncidence u v w hb x)) hab
  have hae : ∀ᵐ y ∂volume, y ∉ f '' schubertCriticalSource u v w hb := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hzero
  have hsub := (ae_restrict_iff_subtype (isOpen_targetBox n).measurableSet).mp
    (ae_restrict_of_ae (s := targetBox n) hae)
  filter_upwards [hsub] with y hy
  rintro ⟨x, hx, heq⟩
  apply hy
  refine ⟨x, hx, ?_⟩
  have hcancel : schubertUnitaryIncidence u v w hb x * G⁻¹ = positiveUnitaryChart hn y := by
    rw [heq, mul_inv_cancel_right]
  have hmatrix := congrArg (fun H : UnitaryPair n => (H.1.val, H.2.val)) hcancel
  change ((schubertIncidence u v w hb x).1 * (G.1⁻¹).val,
    (schubertIncidence u v w hb x).2 * (G.2⁻¹).val) = positiveTargetChart y.val at hmatrix
  change targetCoords _ = y.val
  rw [hmatrix, targetCoords_positiveTargetChart]

/-- Almost every unitary pair has only regular ambient preimages in the closed cube. -/
theorem ae_unitaryPair_schubertFiber_regular {n : ℕ} (hn : 0 < n)
    (u v w : Equiv.Perm (Fin n)) (hb : length w = length u + length v)
    (μ : Measure (UnitaryPair n)) [SFinite μ] [IsMulLeftInvariant μ] :
    ∀ᵐ G : UnitaryPair n ∂μ,
      ∀ x ∈ Icc (0 : Fin (2 * (n * n)) → ℝ) 1,
        schubertUnitaryIncidence u v w hb x = G →
          Function.Injective (fderiv ℝ (schubertIncidence u v w hb) x) := by
  have hae : ∀ᵐ G : UnitaryPair n ∂μ,
      G ∉ schubertUnitaryCriticalValues u v w hb := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using
      measure_schubertUnitaryCriticalValues hn u v w hb μ
  filter_upwards [hae] with G hG
  intro x hx heq
  by_contra hcritical
  exact hG ⟨x, ⟨hx, hcritical⟩, heq⟩

/-- Almost every fiber has an invertible differential in the translated target chart. -/
theorem ae_schubertFiber_coordinate_regular {n : ℕ} (hn : 0 < n)
    (u v w : Equiv.Perm (Fin n)) (hb : length w = length u + length v)
    (μ : Measure (UnitaryPair n)) [SFinite μ] [IsMulLeftInvariant μ] :
    ∀ᵐ G : UnitaryPair n ∂μ,
      ∀ x ∈ Icc (0 : Fin (2 * (n * n)) → ℝ) 1,
        schubertUnitaryIncidence u v w hb x = G →
          (fderiv ℝ (unitaryTranslateCoords G ∘ schubertIncidence u v w hb) x).det ≠ 0 := by
  filter_upwards [ae_unitaryPair_schubertFiber_regular hn u v w hb μ] with G hG
  intro x hx hpoint
  exact unitaryCoordinateDerivative_regular hn _ (contDiff_schubertIncidence 1 u v w hb)
    (schubertIncidence_mem_unitaryGroup u v w hb) x G
    ((schubertUnitaryIncidence_eq_iff u v w hb x G).mp hpoint) (hG x hx hpoint)

end CompactIncidence
