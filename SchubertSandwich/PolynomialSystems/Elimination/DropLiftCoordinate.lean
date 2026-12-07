import SchubertSandwich.PolynomialSystems.Elimination.ResultantDropCoordinate

/-! # Removing the coordinate introduced to close the sign conditions -/

namespace PolynomialSystems

open MvPolynomial
open scoped Classical

variable {K ι : Type*} [Field K] [Fintype ι] {n : ℕ}

/-- Move the extra affine coordinate to the first slot, keeping the chart
coordinate first among the retained projective coordinates. -/
def dropLiftCoordinateEquiv (n : ℕ) : Option (Fin (n + 1)) ≃ Option (Option (Fin n)) where
  toFun := fun i => i.elim (some none) (Fin.cases none (fun j => some (some j)))
  invFun := fun i => i.elim (some 0) (fun j => j.elim none (fun k => some k.succ))
  left_inv := by
    intro i
    cases i with
    | none => rfl
    | some i => cases i using Fin.cases <;> rfl
  right_inv := by
    intro i
    rcases i with _ | (_ | i) <;> rfl

private theorem rename_projectiveLinear {σ τ : Type*} [Fintype σ] [Fintype τ]
    (e : σ ≃ τ) (v : σ → K) :
    rename e (projectiveLinear v) = projectiveLinear (v ∘ e.symm) := by
  simp only [projectiveLinear, map_sum, map_mul, rename_C, rename_X, Function.comp_apply]
  exact Fintype.sum_equiv e _ _ (fun i => by rw [e.symm_apply_apply])

/-- The lowest nonzero coefficient in the removed coordinate retains exactly
the factors nonzero in the remaining coordinates. This includes every factor
with a nonzero affine chart coordinate. -/
theorem first_coefficient_dropLiftCoordinate
    (v : ι → Option (Fin (n + 1)) → K) (hv : ∀ i, v i ≠ 0) {a : K} (ha : a ≠ 0) :
    let e := dropLiftCoordinateEquiv n
    let project := fun i (j : Option (Fin n)) => v i (e.symm (some j))
    let P := optionEquivLeft K (Option (Fin n)) (rename e (C a * ∏ i, projectiveLinear (v i)))
    let k := P.natTrailingDegree
    ∃ s : K, s ≠ 0 ∧ P ≠ 0 ∧
      P.coeff k = C s * ∏ i ∈ Finset.univ.filter (fun i => project i ≠ 0), projectiveLinear
        (project i) ∧
      ∀ i, v i none ≠ 0 → project i ≠ 0 ∧ project i none = v i none ∧
        ∀ j : Fin n, project i (some j) = v i (some j.succ) := by
  let e := dropLiftCoordinateEquiv n
  let w := fun i => v i ∘ e.symm
  let A := Finset.univ.filter (fun i => w i ∘ some = 0)
  have hW (i : ι) : w i ≠ 0 := by
    intro h
    apply hv i
    funext j
    simpa only [w, Function.comp_apply, e.symm_apply_apply, Pi.zero_apply] using congrFun h (e j)
  have hScalar (i : ι) (hi : i ∈ A) : w i none ≠ 0 := by
    intro h
    apply hW i
    funext j
    cases j with
    | none => exact h
    | some j => exact congrFun (Finset.mem_filter.mp hi).2 j
  have h := first_coefficient_projectiveProduct w hW ha
  have hRename :
      rename e (C a * ∏ i, projectiveLinear (v i)) = C a * ∏ i, projectiveLinear (w i) := by
    simp only [map_mul, rename_C, map_prod, rename_projectiveLinear, w]
  dsimp only [e] at hRename
  dsimp only
  rw [hRename]
  refine ⟨a * ∏ i ∈ A, w i none, mul_ne_zero ha (Finset.prod_ne_zero_iff.mpr hScalar), h.1,
    ?_, fun i hi => ⟨fun h => hi (congrFun h none), rfl, fun j => rfl⟩⟩
  rw [h.2.1]
  exact h.2.2

end PolynomialSystems
