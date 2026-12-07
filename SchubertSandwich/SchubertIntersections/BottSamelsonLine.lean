import SchubertSandwich.SchubertIntersections.BottSamelsonSteps
import SchubertSandwich.FlagVarieties.TypeA.Permutations.AdjacentSwaps
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # The two-coordinate line in a middle-step replacement

A subspace of dimension one above a coordinate prefix and contained in the next two-coordinate
prefix contains a nonzero vector supported on those two coordinates. This is the finite or
infinite homogeneous coordinate of the replacement line.
-/

noncomputable section

namespace SchubertIntersections

open FlagVarieties FlagVarieties.Foundations Schubert.FinPermutation Module
open scoped Classical

/-- A one-dimensional replacement modulo the preceding prefix has homogeneous coordinates. -/
theorem exists_adjacent_plane_vector {n : ℕ} (a : AdjacentPosition n)
    (W : Submodule ℂ (Fin n → ℂ))
    (hlo : stdSpan ℂ n a.left.val ≤ W)
    (hhi : W ≤ stdSpan ℂ n (a.right.val + 1))
    (hdim : finrank ℂ W = a.left.val + 1) :
    ∃ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) ∧
      α • Pi.single a.left 1 + β • Pi.single a.right 1 ∈ W := by
  have hprefix : finrank ℂ (stdSpan ℂ n a.left.val) = a.left.val :=
    RingFlag.field_step_finrank (FlagScheme.standardRingFlag n ℂ) a.left.castSucc
  have hnot : ¬ (W : Set (Fin n → ℂ)) ⊆ stdSpan ℂ n a.left.val := by
    intro h
    have heq : W = stdSpan ℂ n a.left.val := le_antisymm h hlo
    rw [heq, hprefix] at hdim
    omega
  obtain ⟨v, hv, hvnot⟩ := Set.not_subset.mp hnot
  let p : Fin n → ℂ := fun i => if i.val < a.left.val then v i else 0
  have hp : p ∈ stdSpan ℂ n a.left.val := by
    apply mem_stdSpan_iff.mpr
    intro i hi
    exact ite_eq_right (not_lt.mpr hi)
  have hpa : p a.left = 0 := by simp [p]
  have hpb : p a.right = 0 := by
    change (if a.right.val < a.left.val then v a.right else 0) = 0
    apply ite_eq_right
    have ha := a.right_val
    omega
  have hab : a.left ≠ a.right := ne_of_lt a.left_lt_right
  have hvector : v - p = v a.left • Pi.single a.left 1 +
      v a.right • Pi.single a.right 1 := by
    ext i
    by_cases hi : i = a.left
    · subst i
      simp [hpa, hab]
    by_cases hj : i = a.right
    · subst i
      simp [hpb, hab.symm]
    have hzero : (v - p) i = 0 := by
      change v i - (if i.val < a.left.val then v i else 0) = 0
      by_cases hpre : i.val < a.left.val
      · rw [ite_eq_left hpre, sub_self]
      · have hia : i.val ≠ a.left.val := fun h => hi (Fin.ext h)
        have hib : i.val ≠ a.right.val := fun h => hj (Fin.ext h)
        have ha := a.right_val
        have hz := (mem_stdSpan_iff.mp (hhi hv)) i (by omega)
        rw [ite_eq_right hpre, hz, sub_zero]
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hi,
      Pi.single_eq_of_ne hj, mul_zero, add_zero] using hzero
  refine ⟨v a.left, v a.right, ?_, ?_⟩
  · by_contra h
    push Not at h
    have hzero : v - p = 0 := by rw [hvector, h.1, h.2, zero_smul, zero_smul, zero_add]
    exact hvnot ((sub_eq_zero.mp hzero).symm ▸ hp)
  · rw [← hvector]
    exact W.sub_mem hv (hlo hp)

end SchubertIntersections
