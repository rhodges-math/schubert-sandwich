import SchubertSandwich.Paper.DyadicPointwise

/-! # Geometric witness certificates at every admissible mesh -/

namespace Sandwich

open CubeCovers CompactIncidence Schubert.FinPermutation Metric Set Matrix

/-- The strict inverse core and the closed outer set bracket the image of a passing cube. -/
theorem dyadicCubeContraction_spec (n p : ℕ) (hn : 2 ≤ n) (hm : DyadicMeshAdmissible n p)
    (u v w : Equiv.Perm (Fin n)) (hb : length w = length u + length v)
    (q : Fin (coordinateDimension n) → ℝ) (data : RationalAffineData (coordinateDimension n))
    (hdata : data.Approximates (schubertCoords u v w hb) (schubertBranchMarker u v w hb)
      q (dyadicCubeEvalError p))
    (hpass : dyadicCubeGood p data) :
    let r := (dyadicCubeSide p : ℝ) / 2
    let F := schubertCoords u v w hb
    InjOn F (closedBall q r) ∧ dyadicCubeInner p data ⊆ F '' ball q r ∧
      F '' ball q r ⊆ F '' closedBall q r ∧ F '' closedBall q r ⊆ dyadicCubeOuter p data := by
  dsimp only
  refine ⟨schubert_good_dyadicCube_injOn u v w hb p q data hdata hpass, ?_,
    image_mono ball_subset_closedBall, ?_⟩
  · intro t ht
    obtain ⟨x, hx, heq, _⟩ :=
      schubert_dyadic_core_unique_root hn u v w hb p q hm data hdata hpass ht
    exact ⟨x, hx, heq⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact schubert_image_mem_dyadicCubeOuter hn u v w hb p q hm data hdata hx

/-- The Newton step is within the transformed affine error of the affine solution. -/
theorem dyadicAffineSolutionError_spec (n p : ℕ) (hn : 2 ≤ n) (hm : DyadicMeshAdmissible n p)
    (u v w : Equiv.Perm (Fin n)) (hb : length w = length u + length v)
    (q : Fin (coordinateDimension n) → ℝ) (data : RationalAffineData (coordinateDimension n))
    (hdata : data.Approximates (schubertCoords u v w hb) (schubertBranchMarker u v w hb)
      q (dyadicCubeEvalError p))
    (hpass : dyadicCubeGood p data) :
    let A := data.realEquiv hpass.1
    ∀ t, ∀ x ∈ closedBall q ((dyadicCubeSide p : ℝ) / 2),
      ‖newtonMap (schubertCoords u v w hb) A t x - (q + A.symm (t - data.realValue))‖ ≤
        ‖data.realInverse‖ * dyadicCubeError n p := by
  intro A t x hx
  have he := schubert_affine_error_le_dyadicCubeError hn u v w hb p q hm data hdata hx
  have heA : ‖schubertCoords u v w hb x - data.realValue - A (x - q)‖ ≤ dyadicCubeError n p := by
    simpa only [A, ← ContinuousLinearEquiv.coe_coe,
      data.realEquiv_toContinuousLinearMap] using he
  simpa only [A, data.realEquiv_symm_toContinuousLinearMap] using
    norm_newtonMap_sub_affine_le (A := A) (t := t) heA

/-- The retained cubes contain every small-distance point and stay below the cutoff over B. -/
theorem dyadicCubeCutoff_spec (n p : ℕ) (hn : 2 ≤ n) (hm : DyadicMeshAdmissible n p)
    (u v w : Equiv.Perm (Fin n)) (hb : length w = length u + length v)
    (q : Fin (coordinateDimension n) → ℝ) (data : RationalAffineData (coordinateDimension n))
    (hdata : data.Approximates (schubertCoords u v w hb) (schubertBranchMarker u v w hb)
      q (dyadicCubeEvalError p)) :
    let cube := closedBall q ((dyadicCubeSide p : ℝ) / 2)
    let g := schubertBranchMarker u v w hb
    ((∃ x ∈ cube, g x < 1 / 2) → cubeRetained data) ∧
      (cubeRetained data → (dyadicCubeOuter p data ∩ targetBox n).Nonempty →
        ∀ x ∈ cube, g x < 1 / 2) := by
  constructor
  · rintro ⟨x, hx, hg⟩
    exact retained_of_small_marker_dyadic hn u v w hb p q hm data hdata hx hg
  · rintro hret ⟨t, hout, ht⟩
    exact retained_dyadic_outer_active hn hm u v w hb q data hdata hret ht hout

/-- Every target in a nonempty outer set is within the common coordinate window. -/
theorem dyadicCubeImageWindow_spec (n p : ℕ) (hn : 2 ≤ n) (hm : DyadicMeshAdmissible n p)
    (u v w : Equiv.Perm (Fin n)) (hb : length w = length u + length v)
    (q : Fin (coordinateDimension n) → ℝ) (data : RationalAffineData (coordinateDimension n))
    (hdata : data.Approximates (schubertCoords u v w hb) (schubertBranchMarker u v w hb)
      q (dyadicCubeEvalError p))
    (t : Fin (coordinateDimension n) → ℝ) (ht : t ∈ dyadicCubeOuter p data) :
    ‖t - data.realValue‖ ≤ ((coverBound n : ℝ) + 1) * (dyadicCubeSide p : ℝ) :=
  dyadicCubeOuter_norm_sub_le (by omega) hm (norm_dyadic_jacobian_le u v w hb q data hdata) ht

end Sandwich
