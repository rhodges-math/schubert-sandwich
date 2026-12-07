import SchubertSandwich.Permanents.Interval
import SchubertSandwich.Permanents.AllocationSlots
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.SetTheory.Cardinal.Finite

/-! # Interval rows and their permanent -/

namespace Permanents

/-- An interval matrix has order-connected row supports. Its permanent counts
the permutations whose selected entries are all true. -/
theorem intervalMatrix_spec {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) :
    (IsIntervalMatrix A ↔ ∀ i, Set.OrdConnected {j | A i j = true}) ∧
    permanent01 A = Nat.card {σ : Equiv.Perm (Fin n) // ∀ i, A i (σ i) = true} := by
  classical
  refine ⟨?_, ?_⟩
  · simp only [Set.ordConnected_def]
    constructor
    · intro h i a ha c hc b hb
      exact h i a b c hb.1 hb.2 ha hc
    · intro h i a b c hab hbc ha hc
      exact h i ha hc ⟨hab, hbc⟩
  · let matchings : Fintype (PerfectMatching A) :=
      @Subtype.fintype _ _ (fun _ => Fintype.decidableForallFintype) inferInstance
    exact (permanent01_eq_card A).trans (@Nat.card_eq_fintype_card _ matchings).symm

/-- Matrix rows are jobs, columns are sites of capacity one, and true entries are allowed. -/
abbrev MatrixUnitAllocation {n : ℕ} (M : Matrix (Fin n) (Fin n) Bool) :=
  CapacityAllocation (fun j p => M j p = true) (fun _ => 1)

/-- Sending every job to its matched column fills exactly one place at every site. -/
noncomputable def matrixUnitAllocationEquiv {n : ℕ} (M : Matrix (Fin n) (Fin n) Bool) :
    MatrixUnitAllocation M ≃ PerfectMatching M where
  toFun a := ⟨Equiv.ofBijective a.val (by
    constructor
    · intro j k hjk
      obtain ⟨p, hp⟩ := Nat.card_eq_one_iff_exists.mp (a.property.2 (a.val k))
      have hj := hp ⟨j, hjk⟩
      have hk := hp ⟨k, rfl⟩
      exact congrArg Subtype.val (hj.trans hk.symm)
    · intro p
      obtain ⟨j, _⟩ := Nat.card_eq_one_iff_exists.mp (a.property.2 p)
      exact ⟨j.val, j.property⟩),
    a.property.1⟩
  invFun σ := ⟨σ.val, σ.property, fun p =>
    Nat.card_eq_one_iff_exists.mpr
      ⟨⟨σ.val.symm p, σ.val.apply_symm_apply p⟩, fun j =>
        Subtype.ext (σ.val.injective (j.property.trans (σ.val.apply_symm_apply p).symm))⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Equiv.ext fun _ => rfl)

/-- The capacity-one instance has exactly as many allocations as the matrix has matchings. -/
theorem permanent01_eq_unitAllocations {n : ℕ} (M : Matrix (Fin n) (Fin n) Bool) :
    permanent01 M = Nat.card (MatrixUnitAllocation M) :=
  (intervalMatrix_spec M).2.trans (Nat.card_congr (matrixUnitAllocationEquiv M).symm)

end Permanents
