import SchubertSandwich.Paper.AffineCertificates
import SchubertSandwich.Paper.DyadicMeshMargins
import SchubertSandwich.CubeCovers.Contraction
import SchubertSandwich.CubeCovers.Taylor

/-! # The Newton and enclosure proofs on a dyadic source cube -/

namespace Sandwich

open Set Metric CompactIncidence Schubert.FinPermutation CubeCovers

/-- The stated source cutoff at a dyadic side. -/
abbrev DyadicMeshAdmissible (n p : ℕ) : Prop :=
  (dyadicCubeSide p : ℝ) ≤ 1 / (1000 * coordinateDimension n * ((coverBound n : ℝ) + 1))

private theorem dyadicCubeEvalError_pos (p : ℕ) : 0 < dyadicCubeEvalError p := by
  unfold dyadicCubeEvalError
  positivity

section CenterErrors

variable {n : ℕ} (u v w : Equiv.Perm (Fin n))
  (hb : length w = length u + length v) (p : ℕ) (q : Fin (coordinateDimension n) → ℝ)

/-- The approximated derivative is uniformly close on its complete source cube. -/
theorem schubert_derivative_error_on_dyadicCube
    (data : CubeCovers.RationalAffineData (coordinateDimension n))
    (hdata : data.Approximates (schubertCoords u v w hb) (schubertBranchMarker u v w hb)
      q (dyadicCubeEvalError p))
    {x : Fin (coordinateDimension n) → ℝ}
    (hx : x ∈ closedBall q
      ((dyadicCubeSide p : ℝ) / 2)) :
    ‖fderiv ℝ (schubertCoords u v w hb) x - data.realLinear‖ ≤
      (dyadicCubeEvalError p : ℝ) + (coverBound n : ℝ) * ((dyadicCubeSide p : ℝ) / 2) := by
  have hbound := (analytic_bounds_global n u v w hb x q).2.1
  have hlocal : ‖fderiv ℝ (schubertCoords u v w hb) x -
      fderiv ℝ (schubertCoords u v w hb) q‖ ≤
      (coverBound n : ℝ) * ((dyadicCubeSide p : ℝ) / 2) := by
    apply (show _ ≤ (coverBound n : ℝ) * ‖x - q‖ by
      simpa only [coverBound_cast, coordinateDimension] using hbound).trans
    exact mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hx) (Nat.cast_nonneg _)
  calc
    _ ≤ ‖fderiv ℝ (schubertCoords u v w hb) x - fderiv ℝ (schubertCoords u v w hb) q‖ +
        ‖fderiv ℝ (schubertCoords u v w hb) q - data.realLinear‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (coverBound n : ℝ) * ((dyadicCubeSide p : ℝ) / 2) + dyadicCubeEvalError p :=
      add_le_add hlocal hdata.2.1
    _ = _ := add_comm _ _

/-- The rational marker estimate controls the marker at every point of its source cube. -/
theorem schubert_marker_error_on_dyadicCube
    (data : CubeCovers.RationalAffineData (coordinateDimension n))
    (hdata : data.Approximates (schubertCoords u v w hb) (schubertBranchMarker u v w hb)
      q (dyadicCubeEvalError p))
    {x : Fin (coordinateDimension n) → ℝ}
    (hx : x ∈ closedBall q
      ((dyadicCubeSide p : ℝ) / 2)) :
    |schubertBranchMarker u v w hb x - (data.marker : ℝ)| ≤
      (dyadicCubeEvalError p : ℝ) + (coverBound n : ℝ) * ((dyadicCubeSide p : ℝ) / 2) := by
  have hbound := (analytic_bounds_global n u v w hb x q).2.2
  have hlocal : |schubertBranchMarker u v w hb x - schubertBranchMarker u v w hb q| ≤
      (coverBound n : ℝ) * ((dyadicCubeSide p : ℝ) / 2) := by
    apply (show _ ≤ (coverBound n : ℝ) * ‖x - q‖ by
      simpa only [coverBound_cast, coordinateDimension] using hbound).trans
    exact mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hx) (Nat.cast_nonneg _)
  calc
    _ ≤ |schubertBranchMarker u v w hb x - schubertBranchMarker u v w hb q| +
        |schubertBranchMarker u v w hb q - (data.marker : ℝ)| := abs_sub_le _ _ _
    _ ≤ (coverBound n : ℝ) * ((dyadicCubeSide p : ℝ) / 2) + dyadicCubeEvalError p :=
      add_le_add hlocal hdata.2.2
    _ = _ := add_comm _ _

end CenterErrors

/-- The rational Jacobian used by the verifier has sup operator norm at most K+1. -/
theorem norm_dyadic_jacobian_le {n p : ℕ} (u v w : Equiv.Perm (Fin n))
    (hb : length w = length u + length v) (q : Fin (coordinateDimension n) → ℝ)
    (data : RationalAffineData (coordinateDimension n))
    (hdata : data.Approximates (schubertCoords u v w hb) (schubertBranchMarker u v w hb)
      q (dyadicCubeEvalError p)) :
    ‖data.realLinear‖ ≤ (coverBound n : ℝ) + 1 := by
  have hbound : ‖fderiv ℝ (schubertCoords u v w hb) q‖ ≤ (coverBound n : ℝ) := by
    simpa only [coverBound_cast] using (analytic_bounds_global n u v w hb q q).1
  have hδ : (dyadicCubeEvalError p : ℝ) ≤ 1 := by
    simp only [dyadicCubeEvalError, Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  calc
    ‖data.realLinear‖ = ‖fderiv ℝ (schubertCoords u v w hb) q -
        (fderiv ℝ (schubertCoords u v w hb) q - data.realLinear)‖ := by
      congr 1
      abel
    _ ≤ ‖fderiv ℝ (schubertCoords u v w hb) q‖ +
        ‖fderiv ℝ (schubertCoords u v w hb) q - data.realLinear‖ := norm_sub_le _ _
    _ ≤ (coverBound n : ℝ) + dyadicCubeEvalError p := add_le_add hbound hdata.2.1
    _ ≤ _ := add_le_add le_rfl hδ

private theorem dyadic_half_condition {n p : ℕ}
    (data : RationalAffineData (coordinateDimension n)) (hgood : dyadicCubeGood p data) :
    ‖data.realInverse‖ * ((dyadicCubeEvalError p : ℝ) +
      (coverBound n : ℝ) * ((dyadicCubeSide p : ℝ) / 2)) ≤ 1 / 4 := by
  have hmesh : (0 : ℝ) ≤ dyadicCubeSide p := by exact_mod_cast (dyadicCubeSide_pos p).le
  have hK : (0 : ℝ) ≤ coverBound n := Nat.cast_nonneg _
  have hhalf : (dyadicCubeEvalError p : ℝ) + (coverBound n : ℝ) * ((dyadicCubeSide p : ℝ) / 2) ≤
      (dyadicCubeEvalError p : ℝ) + (coverBound n : ℝ) * dyadicCubeSide p := by
    nlinarith
  exact (mul_le_mul_of_nonneg_left hhalf (norm_nonneg data.realInverse)).trans hgood.2

variable {n : ℕ} (hn : 2 ≤ n) (u v w : Equiv.Perm (Fin n))
  (hb : length w = length u + length v) (p : ℕ) (q : Fin (coordinateDimension n) → ℝ)
  (hsmall : DyadicMeshAdmissible n p)
  (data : RationalAffineData (coordinateDimension n))
  (hdata : data.Approximates (schubertCoords u v w hb) (schubertBranchMarker u v w hb)
    q (dyadicCubeEvalError p))

include hdata

include hn hsmall in
/-- Taylor's residual is bounded by the fixed quadratic enclosure radius. -/
theorem schubert_affine_error_le_dyadicCubeError {x : Fin (coordinateDimension n) → ℝ}
    (hx : x ∈ closedBall q
      ((dyadicCubeSide p : ℝ) / 2)) :
    ‖schubertCoords u v w hb x - data.realValue -
      data.realLinear (x - q)‖ ≤ dyadicCubeError n p := by
  have hmargin := (dyadicMeshMargins (show 0 < n by omega) hsmall).2.2.2.2.1
  have hδ : (0 : ℝ) ≤ dyadicCubeEvalError p := by exact_mod_cast (dyadicCubeEvalError_pos p).le
  calc
    ‖schubertCoords u v w hb x - data.realValue -
        data.realLinear (x - q)‖ ≤
        affineError (dyadicCubeEvalError p) (coverBound n) ((dyadicCubeSide p : ℝ) / 2) :=
      affine_error_on_closedBall u v w hb _ data hδ hdata.1 hdata.2.1 hx
    _ = (dyadicCubeEvalError p : ℝ) + (dyadicCubeEvalError p : ℝ) * (dyadicCubeSide p : ℝ) / 2 +
        (coverBound n : ℝ) * (dyadicCubeSide p : ℝ) ^ 2 / 8 := by
      unfold affineError
      ring
    _ ≤ dyadicCubeError n p := hmargin.le

include hn hsmall in
/-- Every source-cube point belongs to the corresponding computed good or bad outer box. -/
theorem schubert_image_mem_dyadicCubeOuter {x : Fin (coordinateDimension n) → ℝ}
    (hx : x ∈ closedBall q
      ((dyadicCubeSide p : ℝ) / 2)) :
    schubertCoords u v w hb x ∈ dyadicCubeOuter p data := by
  classical
  have herror := schubert_affine_error_le_dyadicCubeError hn u v w hb p q hsmall data hdata hx
  have hxNorm := mem_closedBall_iff_norm.mp hx
  by_cases hgood : dyadicCubeGood p data
  · rw [dyadicCubeOuter, dite_eq_left hgood]
    exact mem_inverseBox_of_affine_error hxNorm herror
  · rw [dyadicCubeOuter, dite_eq_right hgood]
    exact mem_slabBox_of_affine_error (data.linear.map (algebraMap ℚ ℝ))
      (fun i => (LinearProgramming.slabNormal data.linear i : ℝ)) hxNorm
      (norm_dyadic_jacobian_le u v w hb q data hdata) herror

variable (hgood : dyadicCubeGood p data)

include hgood

/-- A good cube contains at most one preimage of any target. -/
theorem schubert_good_dyadicCube_injOn :
    InjOn (schubertCoords u v w hb)
      (closedBall q ((dyadicCubeSide p : ℝ) / 2)) := by
  let A := data.realEquiv hgood.1
  let C := (dyadicCubeEvalError p : ℝ) + (coverBound n : ℝ) * ((dyadicCubeSide p : ℝ) / 2)
  have hcondition : ‖A.symm.toContinuousLinearMap‖ * C < 1 := by
    simpa only [A, RationalAffineData.realEquiv_symm_toContinuousLinearMap, C] using
      (dyadic_half_condition data hgood).trans_lt (by norm_num)
  apply injOn_of_newtonMap_bound (A := A) (t := 0) hcondition
  intro x hx y hy
  apply norm_newtonMap_sub_le (convex_closedBall _ _)
    (fun z _ => (contDiff_schubertCoords 1 u v w hb).differentiable (by norm_num) z)
    _ hy hx
  intro z hz
  simpa only [A, RationalAffineData.realEquiv_toContinuousLinearMap, C] using
    schubert_derivative_error_on_dyadicCube u v w hb p q data hdata hz

include hn hsmall in
/-- Every target in the core of a good cube has one root strictly inside that cube. -/
theorem schubert_dyadic_core_unique_root {t : Fin (coordinateDimension n) → ℝ}
    (ht : t ∈ dyadicCubeInner p data) :
    ∃ x ∈ ball q ((dyadicCubeSide p : ℝ) / 2),
      schubertCoords u v w hb x = t ∧
        ∀ y ∈ closedBall q
          ((dyadicCubeSide p : ℝ) / 2), schubertCoords u v w hb y = t → y = x := by
  let A := data.realEquiv hgood.1
  let C := (dyadicCubeEvalError p : ℝ) + (coverBound n : ℝ) * ((dyadicCubeSide p : ℝ) / 2)
  have hmesh : (0 : ℝ) ≤ dyadicCubeSide p := by exact_mod_cast (dyadicCubeSide_pos p).le
  have hδ : (0 : ℝ) ≤ dyadicCubeEvalError p := by exact_mod_cast (dyadicCubeEvalError_pos p).le
  have hK : (0 : ℝ) ≤ coverBound n := Nat.cast_nonneg _
  have hcondition : ‖A.symm.toContinuousLinearMap‖ * C < 1 := by
    simpa only [A, RationalAffineData.realEquiv_symm_toContinuousLinearMap, C] using
      (dyadic_half_condition data hgood).trans_lt (by norm_num)
  have ht' : t ∈ innerSet data.realValue A ((dyadicCubeSide p : ℝ) / 2) (dyadicCubeError n p) := by
    simpa only [dyadicCubeInner, dite_eq_left hgood.1, A] using ht
  have hr : (0 : ℝ) ≤ (dyadicCubeSide p : ℝ) / 2 := div_nonneg hmesh (by norm_num)
  have he : 0 ≤ dyadicCubeError n p := by unfold dyadicCubeError; positivity
  have hC : 0 ≤ C := add_nonneg hδ (mul_nonneg hK hr)
  apply exists_unique_preimage_of_inner (F₀ := schubertCoords u v w hb) (A := A)
    (q := q) (f := data.realValue) (t := t)
    (r := (dyadicCubeSide p : ℝ) / 2) (e := dyadicCubeError n p) (C := C) hr he hC
    (fun z _ => (contDiff_schubertCoords 1 u v w hb).differentiable (by norm_num) z)
    _ hcondition _ ht'
  · intro z hz
    simpa only [A, RationalAffineData.realEquiv_toContinuousLinearMap, C] using
      schubert_derivative_error_on_dyadicCube u v w hb p q data hdata hz
  · intro z hz
    exact schubert_affine_error_le_dyadicCubeError hn u v w hb p q hsmall data hdata hz

end Sandwich
