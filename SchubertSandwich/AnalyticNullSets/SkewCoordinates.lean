import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.Algebra.Star.SelfAdjoint
import Mathlib.Tactic.Ring

/-! # Explicit skew-Hermitian coordinates

Diagonal coordinates multiply `i Eii`. An upper coordinate multiplies `Eij - Eji`, and
the reverse coordinate multiplies `i (Eij + Eji)`. These generators form a complex basis.
-/

namespace AnalyticNullSets

open Matrix Module
open scoped Classical Matrix.Norms.Frobenius

variable {ι : Type*} [LinearOrder ι]

/-- The complex linear combination of the explicit skew-Hermitian coordinate generators. -/
noncomputable def skewCoordinates (z : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => if i = j then Complex.I * z i i
    else if i < j then z i j + Complex.I * z j i else -z j i + Complex.I * z i j

/-- The explicit inverse coordinates of the skew-Hermitian generator combination. -/
noncomputable def unskewCoordinates (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => if i = j then -Complex.I * A i i
    else if i < j then (A i j - A j i) / 2 else -Complex.I * (A j i + A i j) / 2

/-- Combining generators and then extracting their coordinates recovers every coordinate. -/
theorem unskew_skewCoordinates (z : Matrix ι ι ℂ) :
    unskewCoordinates (skewCoordinates z) = z := by
  ext i j
  rcases lt_trichotomy i j with hij | hij | hij
  · simp only [unskewCoordinates, skewCoordinates, Matrix.of_apply,
      ne_of_lt hij, (ne_of_lt hij).symm, hij, not_lt_of_gt hij, ite_false, ite_true]
    ring_nf
  · subst j
    simp [unskewCoordinates, skewCoordinates]
    ring_nf
    simp [Complex.I_sq]
  · simp only [unskewCoordinates, skewCoordinates, Matrix.of_apply,
      ne_of_gt hij, (ne_of_gt hij).symm, hij, not_lt_of_gt hij, ite_false, ite_true]
    ring_nf
    simp [Complex.I_sq]

/-- Extracting coordinates and then combining generators recovers every complex matrix. -/
theorem skew_unskewCoordinates (A : Matrix ι ι ℂ) :
    skewCoordinates (unskewCoordinates A) = A := by
  ext i j
  rcases lt_trichotomy i j with hij | hij | hij
  · simp only [unskewCoordinates, skewCoordinates, Matrix.of_apply,
      ne_of_lt hij, (ne_of_lt hij).symm, hij, not_lt_of_gt hij, ite_false, ite_true]
    ring_nf
    simp [Complex.I_sq]
    ring
  · subst j
    simp [unskewCoordinates, skewCoordinates]
    ring_nf
    simp [Complex.I_sq]
  · simp only [unskewCoordinates, skewCoordinates, Matrix.of_apply,
      ne_of_gt hij, (ne_of_gt hij).symm, hij, not_lt_of_gt hij, ite_false, ite_true]
    ring_nf
    simp [Complex.I_sq]
    ring

/-- The explicit skew-Hermitian generators give a complex linear equivalence of matrix space. -/
noncomputable def skewCoordinatesEquiv : Matrix ι ι ℂ ≃ₗ[ℂ] Matrix ι ι ℂ where
  toFun := skewCoordinates
  invFun := unskewCoordinates
  left_inv := unskew_skewCoordinates
  right_inv := skew_unskewCoordinates
  map_add' := by
    intro z w
    ext i j
    simp only [skewCoordinates, Matrix.of_apply, Matrix.add_apply]
    split_ifs <;> ring
  map_smul' := by
    intro c z
    ext i j
    simp only [skewCoordinates, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    split_ifs <;> ring

variable [Fintype ι]

/-- The explicit complex coordinate equivalence is continuous in the matrix topology. -/
noncomputable def skewCoordinatesContinuous : Matrix ι ι ℂ ≃L[ℂ] Matrix ι ι ℂ :=
  skewCoordinatesEquiv.toContinuousLinearEquiv


omit [Fintype ι] in
/-- Real coordinate combinations of the explicit generators are skew-adjoint matrices. -/
theorem skewCoordinates_real_mem (r : Matrix ι ι ℝ) :
    skewCoordinates (Matrix.of fun i j => (r i j : ℂ)) ∈ skewAdjoint (Matrix ι ι ℂ) := by
  rw [skewAdjoint.mem_iff]
  ext i j
  rcases lt_trichotomy i j with hij | hij | hij
  · simp [skewCoordinates, Matrix.star_apply, ne_of_lt hij, (ne_of_lt hij).symm,
      hij, not_lt_of_gt hij]
    ring
  · subst j
    simp [skewCoordinates, Matrix.star_apply]
  · simp [skewCoordinates, Matrix.star_apply, ne_of_gt hij, (ne_of_gt hij).symm,
      hij, not_lt_of_gt hij]
    ring

end AnalyticNullSets
