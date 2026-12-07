import SchubertSandwich.Paper.DyadicGridGeometry
import SchubertSandwich.CompactIncidence.EvaluationCoordinates

/-! # The source subdivision with the angular endpoints identified -/

namespace Sandwich

open Set Metric CompactIncidence Schubert.FinPermutation

/-- The closed dyadic cubes cover the polar space and have disjoint wrapped interiors. -/
theorem dyadicSubdivision_spec (n p : ℕ) (u v w : Equiv.Perm (Fin n))
    (hb : length w = length u + length v) :
    let h : ℝ := dyadicCubeSide p
    let r := h / 2
    let q := fun j : CubeIndex n p => fun i => (dyadicCubeCenter n p j i : ℝ)
    let Q := fun j => closedBall (q j) r
    let I := fun j => ball (q j) r
    let wrap := fun x : Icc (0 : Fin (coordinateDimension n) → ℝ) 1 =>
      wrapSchubertSource u v w hb x.val x.property
    h = ((2 : ℝ) ^ p)⁻¹ ∧
    (∀ j, Q j = {x | ‖x - q j‖ ≤ r} ∧ I j = {x | ‖x - q j‖ < r} ∧ Q j ⊆ Icc 0 1) ∧
    (∀ ω : PolarParameterSpace (schubertWords u v w),
      ∃ j, ω ∈ wrap '' {x | x.val ∈ Q j}) ∧
    ∀ j k, j ≠ k → Disjoint (wrap '' {x | x.val ∈ I j}) (wrap '' {x | x.val ∈ I k}) := by
  dsimp only
  refine ⟨dyadicCubeSide_cast p, ?_, ?_, ?_⟩
  · intro j
    exact ⟨Set.ext fun _ => mem_closedBall_iff_norm, Set.ext fun _ => mem_ball_iff_norm,
      dyadic_closedBall_subset_unitCube n p j⟩
  · intro ω
    have hω := schubertPolarLift_mem_Icc u v w hb ω
    obtain ⟨j, hj⟩ := exists_dyadic_closedBall n p hω
    exact ⟨j, ⟨⟨_, hω⟩, hj, wrapSchubertSource_schubertPolarLift u v w hb ω⟩⟩
  · intro j k hne
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
    have hx' := dyadic_ball_coordinates_strict j hx
    have hy' := dyadic_ball_coordinates_strict k hy
    have hxn := schubertPolarLift_wrap_of_mem_Ico u v w hb x.val x.property
      (fun i => ⟨(hx' i).1.le, (hx' i).2⟩)
    have hyn := schubertPolarLift_wrap_of_mem_Ico u v w hb y.val y.property
      (fun i => ⟨(hy' i).1.le, (hy' i).2⟩)
    have hxy := hyn.symm.trans ((congrArg (schubertPolarLift u v w hb) heq).trans hxn)
    exact Set.disjoint_left.mp (dyadic_balls_disjoint n p hne) hx (hxy ▸ hy)

end Sandwich
