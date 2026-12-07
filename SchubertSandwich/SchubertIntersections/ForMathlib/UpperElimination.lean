import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Block
import Lean.Elab.Tactic.Omega

/-!
# Descending elimination for upper triangular matrices

Above a specified row, either a vector coordinate or the corresponding
coordinate of its upper-triangular image vanishes. Unit diagonal entries force
every vector coordinate above that row to vanish.
Over a field, nonzero diagonal entries satisfy this hypothesis.

## Main results

* `Matrix.eq_zero_above_of_upper_mulVec_of_isUnit` gives the descending elimination step.
-/

namespace Matrix

open scoped Matrix

universe u

/-- Upper elimination with unit diagonal forces vector support below a prescribed row. -/
theorem eq_zero_above_of_upper_mulVec_of_isUnit {K : Type u} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (hA : A.IsUpperTriangular)
    (hdiag : ∀ i, IsUnit (A i i)) (v : Fin n → K) (c : Fin n)
    (h : ∀ r, c < r → v r = 0 ∨ (A *ᵥ v) r = 0) :
    ∀ r, c < r → v r = 0 := by
  have haux : ∀ m : ℕ, ∀ r : Fin n, n - r.val = m → c < r → v r = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro r hm hcr
      rcases h r hcr with hz | hz
      · exact hz
      · have hsum : (A *ᵥ v) r = A r r * v r := by
          rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single r]
          · intro s _ hsr
            rcases lt_or_gt_of_ne hsr with hsr | hrs
            · rw [hA hsr, zero_mul]
            · have hs : v s = 0 := ih (n - s.val) (by omega) s rfl (lt_trans hcr hrs)
              rw [hs, mul_zero]
          · intro hr
            exact (hr (Finset.mem_univ r)).elim
        rw [hsum] at hz
        exact (hdiag r).mul_right_eq_zero.mp hz
  intro r hr
  exact haux (n - r.val) r rfl hr

end Matrix
