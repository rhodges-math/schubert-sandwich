import SchubertSandwich.CompactIncidence.UnitaryLeftCharts
import SchubertSandwich.CompactIncidence.TargetSmoothness
import Mathlib.Analysis.Calculus.Deriv.Abs

/-! # The smooth invariant density in unitary coordinates

Translation to the identity trivializes the tangent spaces. The absolute
Jacobian determinant of this trivialization is positive, smooth and changes
by exactly the ordinary change-of-coordinates Jacobian.
-/

noncomputable section

namespace CompactIncidence

open Set
open scoped Matrix.Norms.Frobenius Topology

variable {n : ℕ}

local notation "Coord" => (Fin (2 * (n * n)) → ℝ)
local notation "Matrices" => (Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ)

private def leftMatrixPairCLM (M : Matrices) : Matrices →L[ℝ] Matrices :=
  ((LinearMap.mulLeft ℝ M.1).prodMap (LinearMap.mulLeft ℝ M.2)).toContinuousLinearMap

private def adjointMatrixPairCLM : Matrices →L[ℝ] Matrices :=
  (((Matrix.conjTransposeLinearEquiv (Fin n) (Fin n) ℝ ℂ).toLinearMap).prodMap
    ((Matrix.conjTransposeLinearEquiv (Fin n) (Fin n) ℝ ℂ).toLinearMap)).toContinuousLinearMap

private theorem fderiv_leftUnitaryTransition (hn : 0 < n) (G : UnitaryPair n)
    {x : Coord} (hx : x ∈ targetBox n) :
    fderiv ℝ (leftUnitaryTransition G) x = (targetCoordsCLM.comp
      (leftMatrixPairCLM (unitaryPairMatrices G))).comp (fderiv ℝ positiveTargetChart x) := by
  let L := targetCoordsCLM.comp (leftMatrixPairCLM (unitaryPairMatrices G))
  have hchart := (positiveTargetChart_analyticOn hn x hx).differentiableAt.hasFDerivAt
  exact (L.hasFDerivAt.comp x hchart).fderiv

/-- The differential of left translation from the chart point to the identity. -/
def leftTrivializedChartDifferential (x : Coord) : Coord →L[ℝ] Coord :=
  (targetCoordsCLM.comp (leftMatrixPairCLM (adjointMatrixPairCLM (positiveTargetChart x)))).comp
    (fderiv ℝ positiveTargetChart x)

/-- The explicit differential agrees with the bounded chart transition. -/
theorem leftTrivializedChartDifferential_eq (hn : 0 < n) (x : targetBox n) :
    leftTrivializedChartDifferential x.val =
      fderiv ℝ (leftUnitaryTransition (positiveUnitaryChart hn x)⁻¹) x.val :=
  (fderiv_leftUnitaryTransition hn (positiveUnitaryChart hn x)⁻¹ x.property).symm

/-- The absolute Jacobian of the left trivialization. -/
def unitaryChartJacobian (x : Coord) : ℝ := |(leftTrivializedChartDifferential x).det|

/-- The differential to the identity chart is invertible at each point of the box. -/
theorem leftTrivializedChart_det_ne_zero (hn : 0 < n) (x : targetBox n) :
    (leftTrivializedChartDifferential x.val).det ≠ 0 := by
  rw [leftTrivializedChartDifferential_eq hn x]
  apply leftUnitaryTransition_det_ne_zero hn
  apply (mem_leftUnitaryOverlap hn _).mpr
  refine ⟨x.property, ?_⟩
  rw [inv_mul_cancel, ← positiveUnitaryChart_zero hn]
  exact mem_range_self _

/-- The invariant chart density is everywhere strictly positive on the box. -/
theorem unitaryChartJacobian_pos (hn : 0 < n) {x : Coord} (hx : x ∈ targetBox n) :
    0 < unitaryChartJacobian x :=
  abs_pos.mpr (leftTrivializedChart_det_ne_zero hn ⟨x, hx⟩)

private theorem contDiffOn_leftChartDifferential_apply (hn : 0 < n) (v : Coord) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => leftTrivializedChartDifferential x v) (targetBox n) := by
  have hchart := (positiveTargetChart_analyticOn hn).contDiffOn (n := (⊤ : ℕ∞))
    (isOpen_targetBox n).uniqueDiffOn
  have hD := (contDiffOn_infty_iff_fderiv_of_isOpen (isOpen_targetBox n)).mp hchart |>.2
  have hf := hD.clm_apply (contDiffOn_const (c := v))
  have ha := adjointMatrixPairCLM.contDiff.comp_contDiffOn hchart
  have hprod := (ha.fst.mul hf.fst).prodMk (ha.snd.mul hf.snd)
  exact targetCoordsCLM.contDiff.comp_contDiffOn hprod

/-- The invariant chart density is smooth on the entire box. -/
theorem contDiffOn_unitaryChartJacobian (hn : 0 < n) :
    ContDiffOn ℝ (⊤ : ℕ∞) (unitaryChartJacobian (n := n)) (targetBox n) := by
  unfold unitaryChartJacobian
  apply ContDiffOn.abs _ (fun x hx => leftTrivializedChart_det_ne_zero hn ⟨x, hx⟩)
  simp only [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', Matrix.det_apply']
  apply ContDiffOn.sum
  intro s _
  apply ContDiffOn.mul contDiffOn_const
  apply contDiffOn_prod
  intro i _
  simp only [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe]
  exact (contDiff_apply ℝ ℝ (s i)).comp_contDiffOn
    (contDiffOn_leftChartDifferential_apply hn (Pi.single i 1))

/-- The density transfers across every left chart transition by the usual Jacobian. -/
theorem unitaryChartJacobian_transition (hn : 0 < n) (G : UnitaryPair n) {x : Coord}
    (hx : x ∈ leftUnitaryOverlap hn G) :
    unitaryChartJacobian x = unitaryChartJacobian (leftUnitaryTransition G x) *
      |(fderiv ℝ (leftUnitaryTransition G) x).det| := by
  obtain ⟨hy, hchart, _⟩ := leftUnitaryTransition_overlap hn G hx
  let y := leftUnitaryTransition G x
  have hbox := ((mem_leftUnitaryOverlap hn G).mp hx).choose
  let X := positiveUnitaryChart hn ⟨x, hbox⟩
  let Y := positiveUnitaryChart hn ⟨y, hy⟩
  have hYX : Y = G * X := hchart
  have hprod : Y⁻¹ * G = X⁻¹ := by rw [hYX, mul_inv_rev, inv_mul_cancel_right]
  have hlocal : leftUnitaryTransition X⁻¹ =ᶠ[𝓝 x]
      (leftUnitaryTransition Y⁻¹ ∘ leftUnitaryTransition G) := by
    filter_upwards [(isOpen_leftUnitaryOverlap hn G).mem_nhds hx] with z hz
    obtain ⟨hz', hzc, _⟩ := leftUnitaryTransition_overlap hn G hz
    let t : targetBox n := ⟨z, ((mem_leftUnitaryOverlap hn G).mp hz).choose⟩
    let t' : targetBox n := ⟨leftUnitaryTransition G z, hz'⟩
    change leftUnitaryTransition X⁻¹ t.val = leftUnitaryTransition Y⁻¹ t'.val
    rw [leftUnitaryTransition_chart hn X⁻¹ t, leftUnitaryTransition_chart hn Y⁻¹ t']
    apply congrArg (targetCoords ∘ unitaryPairMatrices)
    calc
      X⁻¹ * positiveUnitaryChart hn t = (Y⁻¹ * G) * positiveUnitaryChart hn t :=
        congrArg (fun H => H * positiveUnitaryChart hn t) hprod.symm
      _ = Y⁻¹ * (G * positiveUnitaryChart hn t) := mul_assoc _ _ _
      _ = Y⁻¹ * positiveUnitaryChart hn t' := congrArg (fun H => Y⁻¹ * H) hzc.symm
  have hd₁ : DifferentiableAt ℝ (leftUnitaryTransition G) x :=
    ((contDiffOn_leftUnitaryTransition hn G).differentiableOn (by simp) x hbox).differentiableAt
      ((isOpen_targetBox n).mem_nhds hbox)
  have hd₂ : DifferentiableAt ℝ (leftUnitaryTransition Y⁻¹) y :=
    ((contDiffOn_leftUnitaryTransition hn Y⁻¹).differentiableOn (by simp) y hy).differentiableAt
      ((isOpen_targetBox n).mem_nhds hy)
  have hc : leftTrivializedChartDifferential x =
      (leftTrivializedChartDifferential y).comp (fderiv ℝ (leftUnitaryTransition G) x) := by
    rw [leftTrivializedChartDifferential_eq hn ⟨x, hbox⟩,
      leftTrivializedChartDifferential_eq hn ⟨y, hy⟩, ← fderiv_comp x hd₂ hd₁]
    exact hlocal.fderiv_eq
  unfold unitaryChartJacobian
  rw [hc]
  exact (congrArg abs (LinearMap.det_comp _ _)).trans (abs_mul _ _)

end CompactIncidence
