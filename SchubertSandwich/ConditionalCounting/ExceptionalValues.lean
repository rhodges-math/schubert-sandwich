import SchubertSandwich.ConditionalCounting.NearSingular
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Boundary and near-singular values -/

noncomputable section

namespace ConditionalCounting

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The image of the boundary together with images of points of small least expansion. -/
def exceptionalValues {d : ℕ} (F : (Fin d → ℝ) → Fin d → ℝ)
    (A : (Fin d → ℝ) → E →L[ℝ] E) (source boundary : Set (Fin d → ℝ)) (τ : ℝ) :
    Set (Fin d → ℝ) := F '' boundary ∪ F '' {x ∈ source | NearSingular (A x) τ}

variable {d : ℕ}

local notation "X" => (Fin d → ℝ)
local notation "V" => EuclideanSpace ℝ (Fin d)

/-- Use Euclidean norms for the derivative while keeping ordinary target coordinates. -/
def euclideanLift (F : X → X) (x : V) : V := WithLp.toLp 2 (F (WithLp.ofLp x))

/-- A continuously differentiable map remains so in Euclidean coordinates. -/
theorem contDiff_euclideanLift {F : X → X} {k : WithTop ℕ∞}
    (hF : ContDiff ℝ k F) : ContDiff ℝ k (euclideanLift F) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.contDiff.comp
    (hF.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).contDiff)

/-- Derivative of the Euclidean realization, indexed by ordinary source coordinates. -/
def euclideanLiftDerivative (F : X → X) (x : X) : V →L[ℝ] V :=
  fderiv ℝ (euclideanLift F) (WithLp.toLp 2 x)

/-- The boundary and small singular-value images form a compact exceptional set. -/
theorem isCompact_exceptionalValues {F : X → X} (hF : ContDiff ℝ 1 F)
    {source boundary : Set X} (hs : IsCompact source) (hb : IsCompact boundary) (τ : ℝ) :
    IsCompact (exceptionalValues F (euclideanLiftDerivative F) source boundary τ) := by
  apply (hb.image hF.continuous).union
  apply IsCompact.image _ hF.continuous
  apply isCompact_nearSingular hs
  exact ((contDiff_euclideanLift hF).continuous_fderiv (by norm_num)).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.continuous

end ConditionalCounting
