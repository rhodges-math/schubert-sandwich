import SchubertSandwich.Permanents.EligibleCounts
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Eligible counts inside the consecutive vertex blocks

Each vertex contributes its excess only at the deadline ending its block. Every site of that
block therefore sees the same suffix excess.
-/

namespace Permanents

open scoped BigOperators

/-- Only the last deadline in each block carries the corresponding vertex excess. -/
def blockDeadlineExcess {vertices width : ℕ} (excess : Fin vertices → ℤ)
    (site : Fin vertices × Fin width) : ℤ :=
  if site.2.val + 1 = width then excess site.1 else 0

private theorem block_last_after_iff {vertices width : ℕ} (hwidth : 0 < width)
    (site : Fin vertices × Fin width) (vertex : Fin vertices) :
    site.1.val * width + site.2.val ≤ vertex.val * width + (width - 1) ↔
      site.1 ≤ vertex := by
  constructor
  · intro h
    by_contra hle
    have hv : vertex.val < site.1.val := Nat.not_le.mp hle
    have hmul := Nat.mul_le_mul_right width (Nat.succ_le_of_lt hv)
    rw [Nat.succ_mul] at hmul
    omega
  · intro h
    have hmul := Nat.mul_le_mul_right width h
    have hlocal := site.2.isLt
    omega

/-- The suffix sum over deadline sites is the suffix sum over the corresponding vertices. -/
theorem blockSuffixExcess_eq {vertices width : ℕ} (hwidth : 0 < width)
    (excess : Fin vertices → ℤ) (site : Fin vertices × Fin width) :
    (∑ later : Fin vertices × Fin width,
      if site.1.val * width + site.2.val ≤ later.1.val * width + later.2.val then
        blockDeadlineExcess excess later else 0) =
      ∑ vertex, if site.1 ≤ vertex then excess vertex else 0 := by
  classical
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro vertex _
  let last : Fin width := ⟨width - 1, by omega⟩
  rw [Finset.sum_eq_single last]
  · have heq : last.val + 1 = width := by dsimp only [last]; omega
    simp only [blockDeadlineExcess, heq, ↓reduceIte]
    exact if_congr (block_last_after_iff hwidth site vertex) rfl rfl
  · intro position _ hne
    have hnot : position.val + 1 ≠ width := by
      intro h
      apply hne
      apply Fin.ext
      dsimp only [last]
      omega
    simp only [blockDeadlineExcess, hnot, ↓reduceIte, ite_self]
  · simp

/-- Every site sees its capacity plus the suffix excess of its vertex block. -/
theorem eligibleCount_block {vertices width : ℕ} (hwidth : 0 < width)
    (capacity : Fin (vertices * width) → ℤ) (excess : Fin vertices → ℤ)
    (site : Fin vertices × Fin width) :
    eligibleCount (fun later => capacity later +
        blockDeadlineExcess excess (finProdFinEquiv.symm later)) capacity
      (finProdFinEquiv site) =
        capacity (finProdFinEquiv site) +
          ∑ vertex, if site.1 ≤ vertex then excess vertex else 0 := by
  rw [eligibleCount_eq]
  congr 1
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin vertices × Fin width ≃ Fin (vertices * width))]
  simp only [Equiv.symm_apply_apply]
  change (∑ later : Fin vertices × Fin width,
    if site.2.val + width * site.1.val ≤ later.2.val + width * later.1.val then
      blockDeadlineExcess excess later else 0) = _
  simpa only [Nat.mul_comm, Nat.add_comm] using blockSuffixExcess_eq hwidth excess site

end Permanents
