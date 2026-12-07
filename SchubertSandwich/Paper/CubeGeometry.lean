import SchubertSandwich.Paper.DyadicPointwise

/-! # The passing and failing affine tests on a dyadic source mesh -/

namespace Sandwich

open CubeCovers Matrix

/-- The inverse test is the exact real conditioning inequality on the dyadic mesh. -/
theorem conditioning_spec :
  ∀ (n p : ℕ) (data : RationalAffineData (coordinateDimension n)),
    dyadicCubeGood p data ↔
      (data.linear.map (algebraMap ℚ ℝ)).det ≠ 0 ∧
      ‖(Matrix.mulVecLin ((data.linear.map (algebraMap ℚ ℝ))⁻¹)).toContinuousLinearMap‖ *
        ((dyadicCubeEvalError p : ℝ) + (coverBound n : ℝ) * (dyadicCubeSide p : ℝ)) ≤ 1 / 4 := by
  intro n p data
  change (data.linear.det ≠ 0 ∧ _) ↔ _
  constructor
  · rintro ⟨hdet, hcondition⟩
    refine ⟨fun hzero => hdet (data.real_det_eq_zero_iff.mp hzero), ?_⟩
    rwa [← data.realInverse_eq_nonsing_inverse hdet]
  · rintro ⟨hdet, hcondition⟩
    have hdetQ : data.linear.det ≠ 0 :=
      fun hzero => hdet (data.real_det_eq_zero_iff.mpr hzero)
    refine ⟨hdetQ, ?_⟩
    rwa [data.realInverse_eq_nonsing_inverse hdetQ]

/-- The two passing tests measure the affine inverse displacement from the center. -/
theorem inverseSets_spec (n p : ℕ) (data : RationalAffineData (coordinateDimension n))
    (hpass : dyadicCubeGood p data) (t : Fin (coordinateDimension n) → ℝ) :
    let r := (dyadicCubeSide p : ℝ) / 2
    let a := ‖data.realInverse (t - data.realValue)‖
    let margin := ‖data.realInverse‖ * dyadicCubeError n p
    (t ∈ dyadicCubeInner p data ↔ a < r - 2 * margin) ∧
      (t ∈ dyadicCubeOuter p data ↔ a ≤ r + margin) := by
  classical
  dsimp only
  have hsymm : (data.realEquiv hpass.1).symm (t - data.realValue) =
      data.realInverse (t - data.realValue) :=
    congrArg (fun L : (Fin (coordinateDimension n) → ℝ) →L[ℝ]
      (Fin (coordinateDimension n) → ℝ) => L (t - data.realValue))
      (data.realEquiv_symm_toContinuousLinearMap hpass.1)
  constructor
  · rw [dyadicCubeInner, dite_eq_left hpass.1, mem_innerSet_iff, hsymm,
      data.realEquiv_symm_toContinuousLinearMap]
    ring_nf
  · rw [dyadicCubeOuter, dite_eq_left hpass, mem_inverseBox, hsymm,
      data.realEquiv_symm_toContinuousLinearMap]

/-- The failing outer set is exactly the intersection of the coordinate box and computed slab. -/
theorem outerEnclosure_spec :
  ∀ (n p : ℕ) (data : RationalAffineData (coordinateDimension n)),
    IsClosed (dyadicCubeOuter p data) ∧
    ∀ t : Fin (coordinateDimension n) → ℝ, ¬dyadicCubeGood p data →
      (t ∈ dyadicCubeOuter p data ↔
        let normal := fun i => (LinearProgramming.slabNormal data.linear i : ℝ)
        let r := (dyadicCubeSide p : ℝ) / 2
        let ε := dyadicCubeError n p
        ‖t - data.realValue‖ ≤ ((coverBound n : ℝ) + 1) * r + ε ∧
          |normal ⬝ᵥ (t - data.realValue)| ≤
            r * CubeCovers.rowOneNorm (normal ᵥ* data.linear.map (algebraMap ℚ ℝ)) +
                ε * CubeCovers.rowOneNorm normal) := by
  intro n p data
  refine ⟨isClosed_dyadicCubeOuter data, ?_⟩
  intro t hbad
  rw [dyadicCubeOuter, dite_eq_right hbad]
  rfl

end Sandwich
