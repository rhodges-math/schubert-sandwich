import SchubertSandwich.AnalyticNullSets.MatrixCoordinates
import SchubertSandwich.RationalRotations.JetLinear
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Smoothness in Frobenius matrix coordinates

The shared continuous coordinate equivalence identifies smooth matrix families with
their smooth scalar entries. Matrix-valued calculus uses the Frobenius norm throughout.
-/

namespace CompactIncidence

open RationalRotations
open scoped Matrix.Norms.Frobenius

/-- A matrix family is smooth exactly when each scalar entry is smooth. -/
theorem contDiff_matrix_iff {E 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [RCLike 𝕜] {m n : ℕ} {k : WithTop ℕ∞} {f : E → Matrix (Fin m) (Fin n) 𝕜} :
    ContDiff ℝ k f ↔ ∀ i j, ContDiff ℝ k (fun x => f x i j) := by
  let e := AnalyticNullSets.matrixCoordinateEquiv (ι := Fin m) (κ := Fin n) (𝕜 := 𝕜)
  constructor
  · intro hf i j
    exact contDiff_pi.mp ((e.symm.contDiff.restrict_scalars ℝ).comp hf) (i, j)
  · intro hf
    have hcoordinates : ContDiff ℝ k
        (fun x : E => fun ij : Fin m × Fin n => f x ij.1 ij.2) :=
      contDiff_pi.mpr fun ij => hf ij.1 ij.2
    exact (e.contDiff.restrict_scalars ℝ).comp hcoordinates

/-- Evaluation of a scalar matrix entry is smooth in Frobenius coordinates. -/
theorem contDiff_matrix_entry {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (k : WithTop ℕ∞) (i : Fin m) (j : Fin n) :
    ContDiff ℝ k (fun G : Matrix (Fin m) (Fin n) 𝕜 => G i j) :=
  contDiff_matrix_iff.mp contDiff_id i j

/-- Evaluation of a matrix entry as a continuous real linear map in Frobenius norm. -/
noncomputable def matrixEntryCLM {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (i : Fin m) (j : Fin n) : Matrix (Fin m) (Fin n) 𝕜 →L[ℝ] 𝕜 :=
  (ContinuousLinearMap.proj (i, j)).comp
    ((AnalyticNullSets.matrixCoordinateEquiv (𝕜 := 𝕜)).symm.toContinuousLinearMap.restrictScalars ℝ)

/-- The entry linear map evaluates to the selected scalar entry. -/
theorem matrixEntryCLM_apply {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (i : Fin m) (j : Fin n) (M : Matrix (Fin m) (Fin n) 𝕜) :
    matrixEntryCLM i j M = M i j := rfl

/-- A directional matrix derivative evaluates entry by entry. -/
theorem fderiv_matrix_entry {E 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [RCLike 𝕜] {m n : ℕ} {f : E → Matrix (Fin m) (Fin n) 𝕜} {x : E}
    (hf : DifferentiableAt ℝ f x) (i : Fin m) (j : Fin n) (v : E) :
    fderiv ℝ (fun y => f y i j) x v = fderiv ℝ f x v i j := by
  have h := ((matrixEntryCLM i j).hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  exact congrArg (fun L : E →L[ℝ] 𝕜 => L v) h

/-- The first and second matrix derivative arrays evaluate entry by entry. -/
theorem secondJet_matrix_entry {ι E 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [RCLike 𝕜] {m n : ℕ} (directions : ι → E) {f : E → Matrix (Fin m) (Fin n) 𝕜}
    (hf : ContDiff ℝ 2 f) (x : E) (i : Fin m) (j : Fin n) :
    secondJet directions (fun y => f y i j) x =
      (secondJet directions f x).map (fun M : Matrix (Fin m) (Fin n) 𝕜 => M i j) := by
  have h := secondJet_linear_comp directions (matrixEntryCLM i j)
    (hf.differentiable (by norm_num))
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  convert h using 1 <;> rfl

/-- A real-parameter matrix family has a derivative exactly when all its entries do. -/
theorem hasDerivAt_matrix_iff {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    {f : ℝ → Matrix (Fin m) (Fin n) 𝕜} {f' : Matrix (Fin m) (Fin n) 𝕜} {x : ℝ} :
    HasDerivAt f f' x ↔ ∀ i j, HasDerivAt (fun t => f t i j) (f' i j) x := by
  let e := AnalyticNullSets.matrixCoordinateEquiv (ι := Fin m) (κ := Fin n) (𝕜 := 𝕜)
  constructor
  · intro hf i j
    let projection := e.symm.toContinuousLinearMap.restrictScalars ℝ
    have hcoordinates := projection.hasFDerivAt.comp_hasDerivAt x hf
    exact hasDerivAt_pi.mp hcoordinates (i, j)
  · intro hf
    have hcoordinates : HasDerivAt (fun t => fun ij : Fin m × Fin n => f t ij.1 ij.2)
        (fun ij => f' ij.1 ij.2) x := hasDerivAt_pi.mpr fun ij => hf ij.1 ij.2
    exact (e.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x hcoordinates

end CompactIncidence
