import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Triangle
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.MultisetMatching

/-! # Real root indices partition between the two splitting cones -/

namespace PolynomialSystems

open Complex Polynomial Finset
open scoped Classical BigOperators

/-- A real root belongs to precisely one cone when the center is clear. -/
theorem splittingCone_false_iff_not_true {x slope : ℝ} (hγ : 0 < slope) {z : ℂ}
    (hreal : z.im = 0) (hne : z.re ≠ x) :
    splittingCone false x slope z ↔ ¬ splittingCone true x slope z := by
  change |z.im| ≤ slope * (x - z.re) ↔ ¬ |z.im| ≤ slope * (z.re - x)
  rw [hreal, abs_zero, mul_nonneg_iff_of_pos_left hγ, mul_nonneg_iff_of_pos_left hγ,
    sub_nonneg, sub_nonneg]
  constructor
  · intro h h'
    exact hne (le_antisymm h h')
  · exact fun h => (lt_of_not_ge h).le

/-- The two selected real index multisets add to the whole real-root index multiset. -/
theorem realIndices_splitPartition {ι : Type*} [Fintype ι] (roots : ι → ℂ) {x slope : ℝ}
    (hγ : 0 < slope) (hcenter : ∀ i, (roots i).im = 0 → (roots i).re ≠ x) :
    ((univ.val : Multiset ι).filter (fun i => (roots i).im = 0 ∧ splittingCone false x slope
      (roots i))) +
      univ.val.filter (fun i => (roots i).im = 0 ∧ splittingCone true x slope (roots i)) =
        univ.val.filter (fun i => (roots i).im = 0) := by
  let test := fun i : ι => (roots i).im = 0
  let right := fun i : ι => splittingCone true x slope (roots i)
  let left := fun i : ι => splittingCone false x slope (roots i)
  let realRoots := (univ.val : Multiset ι).filter test
  have hf : realRoots.filter left = realRoots.filter (fun i => ¬ right i) := by
    apply Multiset.filter_congr
    intro i hi
    have hr := (Multiset.mem_filter.mp hi).2
    exact splittingCone_false_iff_not_true hγ hr (hcenter i hr)
  change univ.val.filter (fun i => test i ∧ left i) + univ.val.filter (fun i => test i ∧ right i)
    = realRoots
  have hleft : (univ.val : Multiset ι).filter (fun i => test i ∧ left i) = realRoots.filter
    left := by
    rw [Multiset.filter_filter]
    apply Multiset.filter_congr
    intro i _
    exact and_comm
  have hright : (univ.val : Multiset ι).filter (fun i => test i ∧ right i) = realRoots.filter
    right := by
    rw [Multiset.filter_filter]
    apply Multiset.filter_congr
    intro i _
    exact and_comm
  rw [hleft, hright, hf, add_comm]
  exact Multiset.filter_add_not right realRoots

/-- The real parts of the nested cone and real-axis indices are the real
parts of the corresponding joint filter. -/
theorem map_realConeIndices {ι : Type*} [Fintype ι] (roots : ι → ℂ) (side : Bool) (x slope : ℝ) :
    let S := {i : ι // splittingCone side x slope (roots i)}
    (univ.val : Multiset {i : S // (roots i.val).im = 0}).map (fun i => (roots i.val.val).re) =
      ((univ.val : Multiset ι).filter (fun i => (roots i).im = 0 ∧ splittingCone side x slope
        (roots i))).map
        (fun i => (roots i).re) := by
  let part := fun i : ι => splittingCone side x slope (roots i)
  let S := {i : ι // part i}
  let proj := fun i : S => i.val
  let real := fun i : ι => (roots i).im = 0
  let read := fun i : ι => (roots i).re
  change (univ.val : Multiset {i : S // (real ∘ proj) i}).map
    (Subtype.restrict (real ∘ proj) (read ∘ proj)) =
      (univ.val.filter (fun i => real i ∧ part i)).map read
  rw [Finset.univ_val_map_subtype_restrict (read ∘ proj) (real ∘ proj)]
  change ((univ.val : Multiset S).filter (real ∘ proj)).map (read ∘ proj) = _
  have hProj : (univ.val : Multiset S).map proj = (univ.val : Multiset ι).filter part :=
    Finset.univ_val_map_subtype_val part
  rw [← Multiset.map_map, ← Multiset.filter_map, hProj, Multiset.filter_filter]

end PolynomialSystems
