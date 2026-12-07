import SchubertSandwich.CompactIncidence.UnitaryChartRange
import Mathlib.MeasureTheory.Function.Jacobian

/-! # Left transitions of the open unitary chart

Translation is a diffeomorphism between the parts of the chart it maps into
each other. Its derivative is described in the ambient real coordinates.
-/

noncomputable section

namespace CompactIncidence

open Set Filter
open scoped Matrix.Norms.Frobenius Topology

variable {n : ℕ}

/-- Left multiplication of matrix pairs, in ambient coordinates. -/
def leftMatrixPair (M N : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ := (M.1 * N.1, M.2 * N.2)

/-- The ambient formula for translating and reading the coordinates of a unitary pair. -/
def leftUnitaryTransition (G : UnitaryPair n) (x : Fin (2 * (n * n)) → ℝ) :
    Fin (2 * (n * n)) → ℝ :=
  targetCoords (leftMatrixPair (unitaryPairMatrices G) (positiveTargetChart x))

/-- The chart domain on which a prescribed translation remains in the open chart. -/
def leftUnitaryOverlap (hn : 0 < n) (G : UnitaryPair n) :
    Set (Fin (2 * (n * n)) → ℝ) :=
  Subtype.val '' {x : targetBox n | G * positiveUnitaryChart hn x ∈ range (positiveUnitaryChart hn)}

/-- Chart overlaps are open. -/
theorem isOpen_leftUnitaryOverlap (hn : 0 < n) (G : UnitaryPair n) :
    IsOpen (leftUnitaryOverlap hn G) :=
  (isOpen_targetBox n).isOpenMap_subtype_val _
    ((isOpen_range_positiveUnitaryChart hn).preimage
      (continuous_const.mul (continuous_positiveUnitaryChart hn)))

/-- Overlap membership is exactly membership in the box and in the translated chart. -/
theorem mem_leftUnitaryOverlap (hn : 0 < n) (G : UnitaryPair n) {x : Fin (2 * (n * n)) → ℝ} :
    x ∈ leftUnitaryOverlap hn G ↔
      ∃ hx : x ∈ targetBox n,
        G * positiveUnitaryChart hn ⟨x, hx⟩ ∈ range (positiveUnitaryChart hn) := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.property, hy⟩
  · rintro ⟨hx, h⟩
    exact ⟨⟨x, hx⟩, h, rfl⟩

/-- Applying the imaginary-coordinate map to a chart point restores its coordinates. -/
theorem coords_positiveUnitaryChart (hn : 0 < n) (x : targetBox n) :
    targetCoords (unitaryPairMatrices (positiveUnitaryChart hn x)) = x.val :=
  targetCoords_positiveTargetChart x.val

/-- On the chart a left transition agrees with coordinate reading after translation. -/
theorem leftUnitaryTransition_chart (hn : 0 < n) (G : UnitaryPair n) (x : targetBox n) :
    leftUnitaryTransition G x.val =
      targetCoords (unitaryPairMatrices (G * positiveUnitaryChart hn x)) :=
  rfl

/-- The forward transition goes into the inverse overlap, and its chart value is
the prescribed left translate. -/
theorem leftUnitaryTransition_overlap (hn : 0 < n) (G : UnitaryPair n)
    {x : Fin (2 * (n * n)) → ℝ} (hx : x ∈ leftUnitaryOverlap hn G) :
    ∃ hy : leftUnitaryTransition G x ∈ targetBox n,
      positiveUnitaryChart hn ⟨leftUnitaryTransition G x, hy⟩ =
        G * positiveUnitaryChart hn ⟨x, ((mem_leftUnitaryOverlap hn G).mp hx).choose⟩ ∧
      leftUnitaryTransition G x ∈ leftUnitaryOverlap hn G⁻¹ := by
  obtain ⟨y, hy⟩ := ((mem_leftUnitaryOverlap hn G).mp hx).choose_spec
  have hxy : leftUnitaryTransition G x = y.val := by
    rw [← coords_positiveUnitaryChart hn y, hy]
    rfl
  refine ⟨hxy.symm ▸ y.prop, ?_, ?_⟩
  · exact (congrArg (positiveUnitaryChart hn) (Subtype.ext hxy)).trans hy
  · rw [hxy]
    apply (mem_leftUnitaryOverlap hn G⁻¹).mpr
    refine ⟨y.property, ?_⟩
    rw [hy, inv_mul_cancel_left]
    exact mem_range_self _

/-- Inverse translations are inverse on the open overlaps. -/
theorem leftUnitaryTransition_inverse (hn : 0 < n) (G : UnitaryPair n)
    {x : Fin (2 * (n * n)) → ℝ} (hx : x ∈ leftUnitaryOverlap hn G) :
    leftUnitaryTransition G⁻¹ (leftUnitaryTransition G x) = x := by
  obtain ⟨hy, hchart, _⟩ := leftUnitaryTransition_overlap hn G hx
  rw [show leftUnitaryTransition G⁻¹ (leftUnitaryTransition G x) =
    targetCoords (unitaryPairMatrices
      (G⁻¹ * positiveUnitaryChart hn ⟨leftUnitaryTransition G x, hy⟩)) from rfl,
    hchart, inv_mul_cancel_left, coords_positiveUnitaryChart]

/-- Left transitions are smooth on the box. -/
theorem contDiffOn_leftUnitaryTransition (hn : 0 < n) (G : UnitaryPair n) :
    ContDiffOn ℝ ⊤ (leftUnitaryTransition G) (targetBox n) := by
  have h := (positiveTargetChart_analyticOn hn).contDiffOn (n := ⊤)
    (isOpen_targetBox n).uniqueDiffOn
  have hleft (M : Matrix (Fin n) (Fin n) ℂ) :
      ContDiffOn ℝ ⊤ (fun _ : Fin (2 * (n * n)) → ℝ => M) (targetBox n) := contDiffOn_const
  have h₁ := (hleft (unitaryPairMatrices G).1).mul (contDiff_fst.comp_contDiffOn h)
  have h₂ := (hleft (unitaryPairMatrices G).2).mul (contDiff_snd.comp_contDiffOn h)
  exact (contDiff_targetCoords ⊤).comp_contDiffOn (h₁.prodMk h₂)

/-- In a left transition the Jacobian is nonsingular wherever both coordinates exist. -/
theorem leftUnitaryTransition_det_ne_zero (hn : 0 < n) (G : UnitaryPair n)
    {x : Fin (2 * (n * n)) → ℝ} (hx : x ∈ leftUnitaryOverlap hn G) :
    (fderiv ℝ (leftUnitaryTransition G) x).det ≠ 0 := by
  let y := leftUnitaryTransition G x
  obtain ⟨hy, _, _⟩ := leftUnitaryTransition_overlap hn G hx
  have hx' := ((mem_leftUnitaryOverlap hn G).mp hx).choose
  have hG : DifferentiableAt ℝ (leftUnitaryTransition G) x :=
    ((contDiffOn_leftUnitaryTransition hn G).differentiableOn (by simp) x hx').differentiableAt
      ((isOpen_targetBox n).mem_nhds hx')
  have hi : DifferentiableAt ℝ (leftUnitaryTransition G⁻¹) y :=
    ((contDiffOn_leftUnitaryTransition hn G⁻¹).differentiableOn (by simp) y hy).differentiableAt
      ((isOpen_targetBox n).mem_nhds hy)
  have hnear : ∀ᶠ z in 𝓝 x, z ∈ leftUnitaryOverlap hn G :=
    (isOpen_leftUnitaryOverlap hn G).mem_nhds hx
  have hc : (leftUnitaryTransition G⁻¹ ∘ leftUnitaryTransition G) =ᶠ[𝓝 x] id :=
    hnear.mono (fun _ hz => leftUnitaryTransition_inverse hn G hz)
  have hd : (fderiv ℝ (leftUnitaryTransition G⁻¹) y).comp
      (fderiv ℝ (leftUnitaryTransition G) x) = ContinuousLinearMap.id ℝ _ := by
    rw [← fderiv_comp x hi hG, Filter.EventuallyEq.fderiv_eq hc, fderiv_id]
  have hdet := congrArg ContinuousLinearMap.det hd
  change LinearMap.det ((fderiv ℝ (leftUnitaryTransition G⁻¹) y).toLinearMap.comp
      (fderiv ℝ (leftUnitaryTransition G) x).toLinearMap) = LinearMap.det LinearMap.id at hdet
  rw [LinearMap.det_comp, LinearMap.det_id] at hdet
  intro h
  change LinearMap.det (fderiv ℝ (leftUnitaryTransition G) x).toLinearMap = 0 at h
  rw [h, mul_zero] at hdet
  exact zero_ne_one hdet

end CompactIncidence
