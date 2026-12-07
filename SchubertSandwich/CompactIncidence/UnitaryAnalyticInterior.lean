import SchubertSandwich.CompactIncidence.UnitaryChartRange
import Mathlib.Analysis.Analytic.Uniqueness

/-! # The interior of a unitary analytic zero set

Every translated box is a connected analytic chart. If its overlap with the
interior of a zero set is nonempty, the function is zero on the whole chart.
Consequently the interior is also closed.
-/

noncomputable section

namespace CompactIncidence

open Set Filter
open scoped Topology Matrix.Norms.Frobenius

/-- Right multiplication by a unitary pair as a complex-linear map on ambient matrices. -/
def unitaryRightMatrixMul {n : ℕ} (G : UnitaryPair n) :
    (Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) →L[ℂ]
      (Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) :=
  ((LinearMap.mulRight ℂ G.1.val).prodMap (LinearMap.mulRight ℂ G.2.val)).toContinuousLinearMap

/-- Right multiplication on matrices restricts to right multiplication in the group. -/
@[simp] theorem unitaryRightMatrixMul_unitary {n : ℕ} (G H : UnitaryPair n) :
    unitaryRightMatrixMul G (unitaryPairMatrices H) = unitaryPairMatrices (H * G) :=
  rfl

/-- Multiplying by the pair and its inverse leaves every ambient matrix pair unchanged. -/
theorem unitaryRightMatrixMul_inv {n : ℕ} (G : UnitaryPair n)
    (M : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) :
    unitaryRightMatrixMul G (unitaryRightMatrixMul G⁻¹ M) = M := by
  have h₁ : (G.1⁻¹).val * G.1.val = 1 := congrArg Subtype.val (inv_mul_cancel G.1)
  have h₂ : (G.2⁻¹).val * G.2.val = 1 := congrArg Subtype.val (inv_mul_cancel G.2)
  change (M.1 * (G.1⁻¹).val * G.1.val, M.2 * (G.2⁻¹).val * G.2.val) = M
  rw [Matrix.mul_assoc, Matrix.mul_assoc, h₁, h₂, Matrix.mul_one, Matrix.mul_one, Prod.eta]

/-- The translated pullback of an entire function is real-analytic on the box. -/
theorem analyticOnNhd_unitarySection_translate {n : ℕ} (hn : 0 < n)
    {P : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ → ℂ}
    (hP : AnalyticOnNhd ℂ P univ) (G : UnitaryPair n) :
    AnalyticOnNhd ℝ (fun y => P (unitaryRightMatrixMul G (positiveTargetChart y)))
      (targetBox n) := by
  intro y hy
  have h := (hP _ (mem_univ _)).comp
    ((unitaryRightMatrixMul G).analyticAt (positiveTargetChart y))
  exact (h.restrictScalars (𝕜 := ℝ)).comp (positiveTargetChart_analyticOn hn y hy)

/-- The interior of the zero set of an entire function on unitary pairs is closed and open. -/
theorem isClopen_interior_unitaryZeroSet {n : ℕ} (hn : 0 < n)
    {P : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ → ℂ}
    (hP : AnalyticOnNhd ℂ P univ) :
    IsClopen (interior {G : UnitaryPair n | P (unitaryPairMatrices G) = 0}) := by
  let Z : Set (UnitaryPair n) := {G | P (unitaryPairMatrices G) = 0}
  refine ⟨isClosed_of_closure_subset ?_, isOpen_interior⟩
  intro G hG
  let chart : targetBox n → UnitaryPair n := fun y => positiveUnitaryChart hn y * G
  have hchart : IsOpen (range chart) := isOpen_range_positiveUnitaryChart_mul hn G
  have hg : G ∈ range chart := ⟨⟨0, zero_mem_targetBox n⟩, by
    simp only [chart, positiveUnitaryChart_zero, one_mul]⟩
  obtain ⟨G', hG', hI⟩ := (mem_closure_iff.mp hG) _ hchart hg
  obtain ⟨y, rfl⟩ := hG'
  let S := {z : targetBox n | chart z ∈ interior Z}
  let E := (Subtype.val : targetBox n → Fin (2 * (n * n)) → ℝ) '' S
  have hS : IsOpen S := isOpen_interior.preimage
    ((continuous_positiveUnitaryChart hn).mul continuous_const)
  have hE : IsOpen E := (isOpen_targetBox n).isOpenMap_subtype_val _ hS
  have hy : y.val ∈ E := mem_image_of_mem _ hI
  let Q := fun z => P (unitaryRightMatrixMul G (positiveTargetChart z))
  have hzero : Q =ᶠ[𝓝 y.val] 0 := by
    filter_upwards [hE.mem_nhds hy] with z hz
    obtain ⟨a, ha, rfl⟩ := hz
    have h : chart a ∈ Z := interior_subset (show chart a ∈ interior Z from ha)
    exact h
  have hqa := analyticOnNhd_unitarySection_translate hn hP G
  have hEq := hqa.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isPreconnected_targetBox n) y.property hzero
  apply interior_maximal ?_ hchart hg
  rintro _ ⟨z, rfl⟩
  exact hEq z.property

end CompactIncidence
