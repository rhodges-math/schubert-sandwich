import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Euclidean estimates for coordinate expansions

Finite coordinate expansions convert bounds on directional entries into Euclidean
derivative bounds. The carrier of coordinate vectors remains the ordinary function type.
-/

namespace CompactIncidence

variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Cauchy--Schwarz bounds the norm of a finite real linear combination. -/
theorem norm_sum_smul_le_sqrt (c : ι → ℝ) (v : ι → F) :
    ‖∑ i, c i • v i‖ ≤ Real.sqrt (∑ i, c i ^ 2) * Real.sqrt (∑ i, ‖v i‖ ^ 2) := by
  calc
    ‖∑ i, c i • v i‖ ≤ ∑ i, ‖c i • v i‖ := norm_sum_le _ _
    _ = ∑ i, |c i| * ‖v i‖ := by simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ Real.sqrt (∑ i, |c i| ^ 2) * Real.sqrt (∑ i, ‖v i‖ ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = Real.sqrt (∑ i, c i ^ 2) * Real.sqrt (∑ i, ‖v i‖ ^ 2) := by simp only [sq_abs]

/-- The Euclidean size of a real coordinate vector is at most `sqrt(card)` times its sup norm. -/
theorem sqrt_sum_sq_le_sup (v : ι → ℝ) :
    Real.sqrt (∑ i, v i ^ 2) ≤ Real.sqrt (Fintype.card ι) * ‖v‖ := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _), ?_⟩
  calc
    (∑ i, v i ^ 2) ≤ ∑ _i : ι, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ => by
      have h := norm_le_pi_norm v i
      have hi := sq_le_sq₀ (norm_nonneg (v i)) (norm_nonneg v)
      simpa only [Real.norm_eq_abs, sq_abs] using hi.mpr h
    _ = (Fintype.card ι : ℝ) * ‖v‖ ^ 2 := by simp
    _ = (Real.sqrt (Fintype.card ι) * ‖v‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- The Euclidean lift of real sup coordinates costs at most a square-root dimension factor. -/
theorem norm_toLp_two_le {d : ℕ} (y : Fin d → ℝ) :
    ‖WithLp.toLp 2 y‖ ≤ Real.sqrt d * ‖y‖ := by
  rw [PiLp.norm_eq_of_L2]
  simpa only [Real.norm_eq_abs, sq_abs, Fintype.card_fin] using sqrt_sum_sq_le_sup y

/-- Every maximum norm is at most its Euclidean norm on real coordinates. -/
theorem norm_toLp_two_ge {d : ℕ} (v : Fin d → ℝ) :
    ‖v‖ ≤ ‖WithLp.toLp 2 v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    (fun i => PiLp.norm_apply_le (WithLp.toLp 2 v) i)

/-- Uniform real coordinate errors bound the full Euclidean vector error. -/
theorem norm_toLp_two_le_of_entries (y : ι → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hy : ∀ i, |y i| ≤ C) : ‖WithLp.toLp 2 y‖ ≤ Real.sqrt (Fintype.card ι) * C := by
  have hnorm : ‖WithLp.toLp 2 y‖ ≤ Real.sqrt (Fintype.card ι) * ‖y‖ := by
    rw [PiLp.norm_eq_of_L2]
    simpa only [Real.norm_eq_abs, sq_abs] using sqrt_sum_sq_le_sup y
  apply hnorm.trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply (pi_norm_le_iff_of_nonneg hC).mpr
  intro i
  simpa only [Real.norm_eq_abs] using hy i

/-- A real linear map on a finite coordinate space expands in the standard directions. -/
theorem linearMap_apply_eq_sum [DecidableEq ι] (L : (ι → ℝ) →ₗ[ℝ] F) (v : ι → ℝ) :
    L v = ∑ i, v i • L (Pi.single i 1) := by
  have hv : (∑ i, v i • Pi.single i (1 : ℝ)) = v := by
    ext j
    simp [Pi.single_apply]
  calc
    L v = L (∑ i, v i • Pi.single i (1 : ℝ)) := congrArg L hv.symm
    _ = ∑ i, v i • L (Pi.single i 1) := by rw [map_sum]; simp only [map_smul]

/-- Uniform coordinate bounds give a Euclidean bound with a square-root dimension factor. -/
theorem norm_linearMap_apply_le_euclidean [DecidableEq ι]
    (L : (ι → ℝ) →ₗ[ℝ] F) (C : ℝ) (hC : 0 ≤ C)
    (hL : ∀ i, ‖L (Pi.single i 1)‖ ≤ C) (v : ι → ℝ) :
    ‖L v‖ ≤ Real.sqrt (∑ i, v i ^ 2) * Real.sqrt (Fintype.card ι) * C := by
  have hsum : (∑ i, ‖L (Pi.single i 1)‖ ^ 2) ≤ (Fintype.card ι : ℝ) * C ^ 2 := by
    calc
      _ ≤ ∑ _i : ι, C ^ 2 := Finset.sum_le_sum fun i _ => by
        have := hL i
        nlinarith [norm_nonneg (L (Pi.single i 1))]
      _ = _ := by simp
  have hroot : Real.sqrt (∑ i, ‖L (Pi.single i 1)‖ ^ 2) ≤
      Real.sqrt (Fintype.card ι) * C := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg (Real.sqrt_nonneg _) hC, ?_⟩
    calc
      _ ≤ (Fintype.card ι : ℝ) * C ^ 2 := hsum
      _ = (Real.sqrt (Fintype.card ι) * C) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [linearMap_apply_eq_sum L v]
  calc
    _ ≤ Real.sqrt (∑ i, v i ^ 2) * Real.sqrt (∑ i, ‖L (Pi.single i 1)‖ ^ 2) :=
      norm_sum_smul_le_sqrt _ _
    _ ≤ Real.sqrt (∑ i, v i ^ 2) * (Real.sqrt (Fintype.card ι) * C) :=
      mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

/-- Uniform mixed coordinate bounds give a Euclidean bound with one dimension factor. -/
theorem norm_bilinearMap_apply_le_euclidean [DecidableEq ι]
    (L : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] F) (C : ℝ) (hC : 0 ≤ C)
    (hL : ∀ i j, ‖L (Pi.single i 1) (Pi.single j 1)‖ ≤ C) (v w : ι → ℝ) :
    ‖L v w‖ ≤ C * (Fintype.card ι : ℝ) *
      Real.sqrt (∑ i, v i ^ 2) * Real.sqrt (∑ i, w i ^ 2) := by
  have hcoord (i : ι) : ‖L (Pi.single i 1) w‖ ≤
      Real.sqrt (∑ j, w j ^ 2) * Real.sqrt (Fintype.card ι) * C :=
    norm_linearMap_apply_le_euclidean (L (Pi.single i 1)).toLinearMap C hC (hL i) w
  let evaluation : ((ι → ℝ) →L[ℝ] F) →ₗ[ℝ] F :=
    { toFun := fun A => A w
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hbound := norm_linearMap_apply_le_euclidean (evaluation.comp L.toLinearMap)
    (Real.sqrt (∑ j, w j ^ 2) * Real.sqrt (Fintype.card ι) * C)
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hC) hcoord v
  calc
    ‖L v w‖ ≤ Real.sqrt (∑ i, v i ^ 2) * Real.sqrt (Fintype.card ι) *
        (Real.sqrt (∑ j, w j ^ 2) * Real.sqrt (Fintype.card ι) * C) := hbound
    _ = C * (Real.sqrt (Fintype.card ι)) ^ 2 *
        Real.sqrt (∑ i, v i ^ 2) * Real.sqrt (∑ i, w i ^ 2) := by ring
    _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]


end CompactIncidence
