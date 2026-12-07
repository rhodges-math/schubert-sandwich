import SchubertSandwich.Paper.SourceCenterAccuracy
import SchubertSandwich.Paper.SourceGridGeometry
import SchubertSandwich.Paper.CertifiedMeshes
import SchubertSandwich.Paper.CubePredicates
import SchubertSandwich.CompactIncidence.SchubertPeriodicity
import SchubertSandwich.CompactIncidence.EvaluationCoordinates

/-! # Complete certified source-cube construction

The total rational evaluator supplies every cube record. The finite grid
covers the source, its open interiors are disjoint, angular periods agree, and
all scalar affine-error requirements follow from the explicit meshes.
-/

namespace Sandwich

open CubeCovers CompactIncidence Schubert.FinPermutation Set Metric

/-- Distinct cube interiors stay disjoint after identifying the angular faces. -/
theorem polarSourceCubeInteriors_disjoint {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hb : length w = length u + length v) (s : ℕ) {index other : SourceIndex n s}
    (hne : index ≠ other) :
    let wrap := fun x : Icc (0 : Fin (coordinateDimension n) → ℝ) 1 =>
      wrapSchubertSource u v w hb x.val x.property
    let Q := fun j : SourceIndex n s => {x : Icc (0 : Fin (coordinateDimension n) → ℝ) 1 |
      x.val ∈ ball (fun i => (sourceCenter n s j i : ℝ)) ((sourceMesh n s : ℝ) / 2)}
    Disjoint (wrap '' Q index) (wrap '' Q other) := by
  dsimp only
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
  have hx' := source_ball_coordinates_strict index hx
  have hy' := source_ball_coordinates_strict other hy
  have xNorm := schubertPolarLift_wrap_of_mem_Ico u v w hb x.val x.property
    (fun i => ⟨(hx' i).1.le, (hx' i).2⟩)
  have yNorm := schubertPolarLift_wrap_of_mem_Ico u v w hb y.val y.property
    (fun i => ⟨(hy' i).1.le, (hy' i).2⟩)
  have hxy := yNorm.symm.trans ((congrArg (schubertPolarLift u v w hb) heq).trans xNorm)
  exact Set.disjoint_left.mp (source_balls_disjoint n s hne) hx (hxy ▸ hy)

/-- Source cubes and their computed rational records satisfy the complete construction. -/
theorem cubesCertifiedAffineData_spec :
  ∀ (z : List Bool) (hz : Encodings.ValidPermutationTriple z) (hb : inputIsBalanced z),
    2 ≤ inputDimension z → ∀ s : ℕ,
    let n := inputDimension z
    let u := inputPermutation 0 z hz
    let v := inputPermutation 1 z hz
    let w := inputPermutation 2 z hz
    let balance := (inputIsBalanced_iff z hz).mp hb
    let h : ℝ := sourceMesh n s
    let δ : ℝ := targetMesh n s
    let K : ℝ := coverBound n
    (∀ x ∈ Icc (0 : Fin (coordinateDimension n) → ℝ) 1,
      ∃ index : SourceIndex n s,
        x ∈ closedBall (fun i => (sourceCenter n s index i : ℝ)) (h / 2)) ∧
    (∀ index : SourceIndex n s,
      closedBall (fun i => (sourceCenter n s index i : ℝ)) (h / 2) ⊆ Icc 0 1 ∧
      (∀ i, sourceCenter n s index i =
        (2 * ((index i).val : ℚ) + 1) / (2 : ℚ) ^ (sourcePrecision n s + 1)) ∧
      (sourceCenterCoefficientData z s index).Approximates
        (schubertCoords u v w balance) (schubertBranchMarker u v w balance)
        (fun i => (sourceCenter n s index i : ℝ)) δ) ∧
    (∀ index other : SourceIndex n s, index ≠ other →
      Disjoint (ball (fun i => (sourceCenter n s index i : ℝ)) (h / 2))
        (ball (fun i => (sourceCenter n s other i : ℝ)) (h / 2))) ∧
    (let wrap := fun x : Icc (0 : Fin (coordinateDimension n) → ℝ) 1 =>
      wrapSchubertSource u v w balance x.val x.property
     let Q := fun j : SourceIndex n s => {x : Icc (0 : Fin (coordinateDimension n) → ℝ) 1 |
      x.val ∈ ball (fun i => (sourceCenter n s j i : ℝ)) (h / 2)}
     ∀ index other : SourceIndex n s, index ≠ other →
       Disjoint (wrap '' Q index) (wrap '' Q other)) ∧
    (∀ (x : Fin (coordinateDimension n) → ℝ) (m : Fin (coordinateDimension n) → ℤ),
      (∀ i, m (finCongr (schubertWords_dimension u v w balance)
        (sourceIndexEquiv (schubertWords u v w) (Sum.inl i))) = 0) →
      schubertIncidence u v w balance (fun i => x i + m i) =
        schubertIncidence u v w balance x) ∧
    δ = h ^ 3 ∧ cubeError n s = K * h ^ 2 / 4 ∧
    h ≤ 1 / (1000 * coordinateDimension n * (K + 1)) ∧ δ ≤ K * h ^ 2 / 32 ∧
    δ + δ * h / 2 + K * h ^ 2 / 8 < cubeError n s ∧
    ((2 : ℝ) ^ evaluationPrecision n s)⁻¹ ≤ δ / Real.sqrt (coordinateDimension n : ℝ) := by
  intro z hz hb hn s
  dsimp only
  have hmargins := meshMargins (n := inputDimension z) (by omega : 0 < inputDimension z) s
  refine ⟨?_, ?_, ?_, ?_, ?_, hmargins.2.2.1, rfl, hmargins.1,
    hmargins.2.2.2.1, hmargins.2.2.2.2.1, evaluation_error_le_target_div_sqrt hn s⟩
  · intro x hx
    exact exists_source_closedBall (inputDimension z) s hx
  · intro index
    exact ⟨source_closedBall_subset_unitCube (inputDimension z) s index,
      sourceCenter_eq_fraction (inputDimension z) s index,
      sourceCenterCoefficientData_accurate z hz hb s index⟩
  · intro index other hne
    exact source_balls_disjoint (inputDimension z) s hne
  · intro index other hne
    exact polarSourceCubeInteriors_disjoint _ _ _ _ s hne
  · intro x m hr
    exact schubertIncidence_add_integer_angles _ _ _ _ x m hr

end Sandwich
