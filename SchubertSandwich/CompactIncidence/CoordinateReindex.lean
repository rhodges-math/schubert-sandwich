import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Pi

/-! # Isometric reindexing of real coordinates

Precomposition by a finite index equivalence preserves the real sup norm. The linear
isometry packages the source transport used by the canonical Schubert coordinates.
-/

namespace CompactIncidence

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Reindex a real coordinate vector by an index equivalence, preserving its sup norm. -/
def coordinateReindex (e : ι ≃ κ) : (κ → ℝ) ≃ₗᵢ[ℝ] (ι → ℝ) where
  toLinearEquiv := (LinearEquiv.piCongrLeft ℝ (fun _ : κ => ℝ) e).symm
  norm_map' x := by
    change ‖(fun i => x (e i))‖ = ‖x‖
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i => norm_le_pi_norm x (e i)
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (fun i => x (e i)))).mpr
      intro j
      simpa only [Equiv.apply_symm_apply] using
        norm_le_pi_norm (fun i => x (e i)) (e.symm j)

/-- Reindexing evaluates by precomposing the coordinate function. -/
theorem coordinateReindex_apply (e : ι ≃ κ) (x : κ → ℝ) (i : ι) :
    coordinateReindex e x i = x (e i) := rfl

/-- Coordinate basis vectors follow the inverse index equivalence under precomposition. -/
theorem coordinateReindex_single [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (j : κ) (c : ℝ) :
    coordinateReindex e (Pi.single j c) = Pi.single (e.symm j) c := by
  funext i
  by_cases hij : i = e.symm j
  · subst i
    simp only [coordinateReindex_apply, Equiv.apply_symm_apply, Pi.single_eq_same]
  · have he : e i ≠ j := fun h => hij
      ((e.symm_apply_apply i).symm.trans (congrArg e.symm h))
    simp [coordinateReindex_apply, hij, he]

/-- Coordinate transport preserves the closed unit cube. -/
theorem coordinateReindex_mem_Icc (e : ι ≃ κ) (x : κ → ℝ) :
    coordinateReindex e x ∈ Set.Icc 0 1 ↔ x ∈ Set.Icc 0 1 := by
  change (∀ i, 0 ≤ x (e i)) ∧ (∀ i, x (e i) ≤ 1) ↔
    (∀ j, 0 ≤ x j) ∧ (∀ j, x j ≤ 1)
  constructor
  · intro h
    constructor
    · intro j
      obtain ⟨i, rfl⟩ := e.surjective j
      exact h.1 i
    · intro j
      obtain ⟨i, rfl⟩ := e.surjective j
      exact h.2 i
  · intro h
    exact ⟨fun i => h.1 (e i), fun i => h.2 (e i)⟩

end CompactIncidence
