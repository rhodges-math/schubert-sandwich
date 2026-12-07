import SchubertSandwich.Permanents.OrientationIntervalExpansion
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.BigOperators.ModEq

/-! # The graph-to-interval allocation congruence

The signed polynomial groups orientations by their indegree vector.
Extracting the capacity coefficient kills every unequal vector modulo the chosen power of two.
The even target sum on the negative part makes the surviving sign positive.
-/

noncomputable section

namespace Permanents

open scoped Classical BigOperators

/-- The degree bounds make interval counts congruent to the target orientation count. -/
theorem orientationInterval_congr {V E s : ℕ} (hs : 0 < s) (L : ℕ)
    (endpoints : Fin E → Fin V × Fin V) (b : Fin V → ℕ)
    (hcross : ∀ edge, (endpoints edge).1.val < L ∧ L ≤ (endpoints edge).2.val)
    (hb : ∀ v, b v ≤ 2) (hdegree : ∀ v, orientationDegree endpoints v - b v ≤ 2)
    (hbalance : ∑ v, b v = E) (heven : Even (∑ v : Fin V, if v.val < L then b v else 0)) :
    Nat.ModEq (2 ^ s)
      (Nat.card (CapacityAllocation (orientationIntervalAllowed s endpoints b)
        (deadlineBlockCapacity V s))) (orientationCount endpoints b) := by
  let B : Fin V → Fin (Fintype.card (Fin E) + 1) := fun v => ⟨b v, by
    have hv : b v ≤ ∑ w : Fin V, b w :=
      Finset.single_le_sum (fun w _ => Nat.zero_le (b w)) (Finset.mem_univ v)
    rw [hbalance] at hv
    simpa only [Fintype.card_fin] using Nat.lt_succ_of_le hv⟩
  have hterm (β : Fin V → Fin (Fintype.card (Fin E) + 1)) :
      let β' := fun v => (β v).val
      let count := (orientationCount endpoints β' : ℤ)
      Int.ModEq ((2 : ℤ) ^ s)
        (count * (-1 : ℤ) ^ (∑ v : Fin V, if v.val < L then β' v else 0) *
          (Nat.card (deadlineBlockAllocations s β' b) : ℤ))
        (if β = B then (orientationCount endpoints b : ℤ) else 0) := by
    let β' := fun v => (β v).val
    dsimp only
    by_cases ht : β = B
    · subst β
      change Int.ModEq ((2 : ℤ) ^ s)
        ((orientationCount endpoints b : ℤ) *
          (-1 : ℤ) ^ (∑ v : Fin V, if v.val < L then b v else 0) *
          (Nat.card (deadlineBlockAllocations s b b) : ℤ))
        (if B = B then (orientationCount endpoints b : ℤ) else 0)
      rw [heven.neg_one_pow, deadlineBlock_count_diagonal hs b hb, Int.natCast_one,
        mul_one, mul_one, ite_eq_left rfl]
    · by_cases hz : orientationCount endpoints β' = 0
      · change Int.ModEq ((2 : ℤ) ^ s)
          ((orientationCount endpoints β' : ℤ) * _ * _) _
        rw [hz, Int.natCast_zero, zero_mul, zero_mul, ite_eq_right ht]
      have hn : Nonempty (TargetOrientation endpoints β') := by
        by_contra h
        exact hz (Finite.card_eq_zero_iff.mpr ⟨fun t => h ⟨t⟩⟩)
      obtain ⟨direction⟩ := hn
      have hβ : orientationIndegree endpoints direction.val = β' :=
        funext direction.property
      have hsum : ∑ v, β' v = ∑ v, b v := by
        simpa only [← hβ, Fintype.card_fin, hbalance] using
          sum_orientationIndegree endpoints direction.val
      have hlo (v : Fin V) : -2 ≤ (β' v : ℤ) - b v := by
        have := hb v
        omega
      have hhi (v : Fin V) : (β' v : ℤ) - b v ≤ 2 := by
        have hind := orientationIndegree_le_degree endpoints direction.val v
        rw [hβ] at hind
        have := hdegree v
        omega
      have hne : β' ≠ b := by
        intro heq
        apply ht
        funext v
        exact Fin.ext (congrFun heq v)
      have hdiv : (2 : ℤ) ^ s ∣ (Nat.card (deadlineBlockAllocations s β' b) : ℤ) := by
        exact_mod_cast deadlineBlock_count_off_diagonal hs β' b hb hlo hhi hsum hne
      rw [ite_eq_right ht]
      exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hdiv _)
  apply Int.natCast_modEq_iff.mp
  rw [Nat.cast_pow, Nat.cast_ofNat,
    orientationInterval_count_eq_grouped hs L endpoints b hb hcross]
  have h := Int.ModEq.sum (s := Finset.univ) (fun β _ => hterm β)
  simpa only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h

/-- Adding the forced singleton jobs preserves the initial interval allocation count exactly. -/
theorem orientationTwo_count {V E s : ℕ} (endpoints : Fin E → Fin V × Fin V) (b : Fin V → ℕ) :
    Nat.card (CapacityAllocation (orientationTwoAllowed s endpoints b) (fun _ => 2)) =
      Nat.card (CapacityAllocation (orientationIntervalAllowed s endpoints b)
        (deadlineBlockCapacity V s)) := by
  have hcap (site : Fin (V * (2 * s))) :
      deadlineBlockCapacity V s site = 1 ∨ deadlineBlockCapacity V s site = 2 := by
    unfold deadlineBlockCapacity deadlineLocalCapacity
    split_ifs <;> simp only [true_or, or_true]
  rw [← raise_one_two_capacities (deadlineBlockCapacity V s) hcap]
  convert card_forcedJobAllocations (orientationIntervalAllowed s endpoints b)
    (deadlineBlockCapacity V s) (fun site => deadlineBlockCapacity V s site = 1) using 1
  congr!

/-- The capacity-two interval instance has the graph's target-orientation residue. -/
theorem orientationTwo_congr {V E s : ℕ} (hs : 0 < s) (L : ℕ)
    (endpoints : Fin E → Fin V × Fin V) (b : Fin V → ℕ)
    (hcross : ∀ edge, (endpoints edge).1.val < L ∧ L ≤ (endpoints edge).2.val)
    (hb : ∀ v, b v ≤ 2) (hdegree : ∀ v, orientationDegree endpoints v - b v ≤ 2)
    (hbalance : ∑ v, b v = E) (heven : Even (∑ v : Fin V, if v.val < L then b v else 0)) :
    Nat.ModEq (2 ^ s)
      (Nat.card (CapacityAllocation (orientationTwoAllowed s endpoints b) (fun _ => 2)))
      (orientationCount endpoints b) := by
  rw [orientationTwo_count]
  exact orientationInterval_congr hs L endpoints b hcross hb hdegree hbalance heven

end Permanents
