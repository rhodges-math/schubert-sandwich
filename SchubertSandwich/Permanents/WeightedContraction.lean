import SchubertSandwich.Permanents.Permanent
import Mathlib.GroupTheory.Perm.Option

/-! # Contraction of a private cycle-cover vertex

A private vertex has a loop and one outgoing edge. A cycle cover either leaves
it on its loop or inserts it before that outgoing target. Removing the private vertex
adds its weighted incoming row to the target row.
-/

namespace Permanents

open Equiv Finset

/-- The permanent is additive in one row while all other rows remain fixed. -/
theorem permanent_updateRow_add {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (A : Matrix ι ι R) (j : ι) (u v : ι → R) :
    permanent (A.updateRow j (u + v)) = permanent (A.updateRow j u) +
      permanent (A.updateRow j v) := by
  have hprod (σ : Equiv.Perm ι) (w : ι → R) :
      (∏ i, (A.updateRow j w) i (σ i)) =
        w (σ j) * ∏ i ∈ univ.erase j, A i (σ i) := by
    rw [← mul_prod_erase _ _ (mem_univ j)]
    simp only [Matrix.updateRow_self]
    congr 1
    apply prod_congr rfl
    intro i hi
    exact congrFun (Matrix.updateRow_ne (ne_of_mem_erase hi)) (σ i)
  rw [permanent_eq_sum (A.updateRow j (u + v)),
    permanent_eq_sum (A.updateRow j u), permanent_eq_sum (A.updateRow j v), ← sum_add_distrib]
  apply sum_congr rfl
  intro σ _
  rw [hprod, hprod, hprod, Pi.add_apply, add_mul]

/-- Add one private vertex, with a loop, incoming row, and one weighted outgoing edge. -/
def oneOutMatrix {ι R : Type*} [DecidableEq ι] [Zero R]
    (A : Matrix ι ι R) (target : ι) (incoming : ι → R) (outgoing loopWeight : R) :
    Matrix (Option ι) (Option ι) R
  | none, none => loopWeight
  | none, some j => incoming j
  | some i, none => if i = target then outgoing else 0
  | some i, some j => A i j

/-- Permutation decomposition expands a permanent at the adjoined private column. -/
theorem permanent_expand_option {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (A : Matrix (Option ι) (Option ι) R) :
    permanent A = ∑ p : Option ι, A p none * permanent
      (fun i j : ι => A (Equiv.swap none p (some i)) (some j)) := by
  calc
    _ = ∑ p : Option ι × Equiv.Perm ι,
        ∏ i, A (Equiv.Perm.decomposeOption.symm p i) i := by
      exact (Equiv.Perm.decomposeOption.symm.sum_comp _).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro p _
      simp only [Fintype.prod_option, Equiv.Perm.decomposeOption_symm_apply,
        Equiv.Perm.mul_apply, Equiv.optionCongr_apply, Option.map_none, Option.map_some,
        Equiv.swap_apply_left]
      change (∑ σ : Equiv.Perm ι, A p none * ∏ i,
        A (Equiv.swap none p (some (σ i))) (some i)) =
        A p none * ∑ σ : Equiv.Perm ι, ∏ i,
          A (Equiv.swap none p (some (σ i))) (some i)
      rw [Finset.mul_sum]

/-- The private vertex is either on its weighted loop or inserted before the target row. -/
theorem permanent_oneOutMatrix {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (A : Matrix ι ι R) (target : ι) (incoming : ι → R)
    (outgoing loopWeight : R) :
    permanent (oneOutMatrix A target incoming outgoing loopWeight) =
      loopWeight * permanent A + outgoing * permanent (A.updateRow target incoming) := by
  rw [permanent_expand_option, Fintype.sum_option]
  have hnone : (fun i j : ι => oneOutMatrix A target incoming outgoing loopWeight
      (Equiv.swap none none (some i)) (some j)) = A := by
    funext i j
    simp only [Equiv.swap_self, Equiv.refl_apply, oneOutMatrix]
  have htarget : (fun i j : ι => oneOutMatrix A target incoming outgoing loopWeight
      (Equiv.swap none (some target) (some i)) (some j)) = A.updateRow target incoming := by
    funext i j
    by_cases hi : i = target
    · subst i
      simp only [Equiv.swap_apply_right, oneOutMatrix, Matrix.updateRow_self]
    · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using hi)]
      exact (congrFun (Matrix.updateRow_ne hi) j).symm
  have hsum : (∑ p : ι, (if p = target then outgoing else 0) * permanent
      (fun i j : ι => oneOutMatrix A target incoming outgoing loopWeight
        (Equiv.swap none (some p) (some i)) (some j))) =
      outgoing * permanent (A.updateRow target incoming) := by
    rw [sum_eq_single target]
    · rw [ite_eq_left rfl, htarget]
    · intro p _ hp
      rw [ite_eq_right hp, zero_mul]
    · intro h
      exact (h (mem_univ target)).elim
  change loopWeight * permanent (fun i j : ι => oneOutMatrix A target incoming outgoing loopWeight
      (Equiv.swap none none (some i)) (some j)) +
    (∑ p : ι, (if p = target then outgoing else 0) * permanent
      (fun i j : ι => oneOutMatrix A target incoming outgoing loopWeight
        (Equiv.swap none (some p) (some i)) (some j))) = _
  rw [hnone, hsum]

/-- With a unit loop, contraction adds outgoing weight times the incoming row. -/
theorem permanent_oneOutMatrix_unit {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (A : Matrix ι ι R) (target : ι) (incoming : ι → R) (outgoing : R) :
    permanent (oneOutMatrix A target incoming outgoing 1) =
      permanent (A.updateRow target (fun j => A target j + outgoing * incoming j)) := by
  rw [permanent_oneOutMatrix, one_mul]
  have hadd := permanent_updateRow_add A target (A target) (outgoing • incoming)
  rw [Matrix.updateRow_eq_self] at hadd
  have hscale : permanent (A.updateRow target (outgoing • incoming)) =
      outgoing * permanent (A.updateRow target incoming) :=
    Matrix.permanent_updateRow_smul A target outgoing incoming
  rw [hscale] at hadd
  exact hadd.symm

end Permanents
