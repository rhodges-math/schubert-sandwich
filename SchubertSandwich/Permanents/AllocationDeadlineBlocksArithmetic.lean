import SchubertSandwich.Permanents.AllocationDeadlineBlocks
import Mathlib.Data.Nat.ModEq

/-! # Powers of two from the last unequal deadline block

Every site in a block sees the same suffix excess. Zero excess has one
choice at every site. At the last nonzero excess, one half of the block
contributes an even binomial choice at each of its segment-count sites.
-/

namespace Permanents

open scoped BigOperators

/-- The binomial factor contributed by one vertex block with a fixed suffix excess. -/
def deadlineBlockFactor (s : ℕ) (excess : ℤ) : ℕ :=
  ∏ position : Fin (2 * s),
    (((deadlineLocalCapacity s position : ℤ) + excess).toNat).choose
      (deadlineLocalCapacity s position)

/-- The two halves of a block contribute repeated capacity-one and capacity-two choices. -/
theorem deadlineBlockFactor_split (s : ℕ) (excess : ℤ) :
    deadlineBlockFactor s excess =
      ((1 + excess).toNat.choose 1) ^ s * ((2 + excess).toNat.choose 2) ^ s := by
  have h (width : ℕ) (hw : width = s + s) : (∏ position : Fin width,
      (((if position.val < s then 1 else 2 : ℕ) : ℤ) + excess).toNat.choose
        (if position.val < s then 1 else 2)) =
      ((1 + excess).toNat.choose 1) ^ s * ((2 + excess).toNat.choose 2) ^ s := by
    subst width
    rw [Fin.prod_univ_add]
    have hleft (i : Fin s) : (i.castAdd s).val < s := i.is_lt
    have hright (i : Fin s) : ¬(i.natAdd s).val < s := by change ¬s + i.val < s; omega
    simp only [hleft, hright, ite_true, ite_false, Nat.cast_one, Nat.cast_ofNat,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact h (2 * s) (two_mul s)

/-- A zero suffix excess gives a unique filling of the whole block. -/
theorem deadlineBlockFactor_zero (s : ℕ) : deadlineBlockFactor s 0 = 1 := by
  rw [deadlineBlockFactor_split]
  norm_num

/-- Every nonzero excess between minus two and two contributes a full segment power of two. -/
theorem deadlineBlockFactor_dvd {s : ℕ} (hs : 0 < s) (excess : ℤ)
    (hlo : -2 ≤ excess) (hhi : excess ≤ 2) (hne : excess ≠ 0) :
    2 ^ s ∣ deadlineBlockFactor s excess := by
  have hcases : excess = -2 ∨ excess = -1 ∨ excess = 1 ∨ excess = 2 := by omega
  rw [deadlineBlockFactor_split]
  rcases hcases with rfl | rfl | rfl | rfl
  · norm_num [Nat.ne_of_gt hs]
  · norm_num [Nat.ne_of_gt hs]
  · norm_num
  · norm_num
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (by decide : 2 ∣ 6) s) _

noncomputable section

open scoped Classical

/-- Matching vertex labels leave exactly one capacity allocation. -/
theorem deadlineBlock_count_diagonal {V s : ℕ} (hs : 0 < s) (b : Fin V → ℕ)
    (hb : ∀ v, b v ≤ 2) : Nat.card (deadlineBlockAllocations s b b) = 1 := by
  rw [deadlineBlock_count_product hs b b hb rfl]
  have hzero (v : Fin V) :
      (∑ later : Fin V, if v ≤ later then (b later : ℤ) - b later else 0) = 0 := by
    simp only [sub_self, ite_self, Finset.sum_const_zero]
  simp only [hzero]
  change (∏ _ : Fin V, deadlineBlockFactor s 0) = 1
  simp only [deadlineBlockFactor_zero, Finset.prod_const_one]

/-- Unequal balanced labels contribute a multiple of the segment power of two. -/
theorem deadlineBlock_count_off_diagonal {V s : ℕ} (hs : 0 < s) (β b : Fin V → ℕ)
    (hb : ∀ v, b v ≤ 2) (hlo : ∀ v, -2 ≤ (β v : ℤ) - b v)
    (hhi : ∀ v, (β v : ℤ) - b v ≤ 2) (hbalance : ∑ v, β v = ∑ v, b v)
    (hne : β ≠ b) : 2 ^ s ∣ Nat.card (deadlineBlockAllocations s β b) := by
  let changed := Finset.univ.filter (fun v => β v ≠ b v)
  have hchanged : changed.Nonempty := by
    by_contra h
    apply hne
    funext v
    by_contra hv
    exact h ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
  let last := changed.max' hchanged
  have hlastmem : last ∈ changed := Finset.max'_mem changed hchanged
  have hlast : β last ≠ b last := (Finset.mem_filter.mp hlastmem).2
  have hlater : ∀ v, last < v → (β v : ℤ) - b v = 0 := by
    intro v hv
    by_cases he : β v = b v
    · rw [he, sub_self]
    · have hm : v ∈ changed := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
      have hle : v ≤ last := Finset.le_max' _ _ hm
      exact (not_lt_of_ge hle hv).elim
  have hd : 2 ^ s ∣ deadlineBlockFactor s ((β last : ℤ) - b last) :=
    deadlineBlockFactor_dvd hs _ (hlo last) (hhi last) (by omega)
  rw [deadlineBlock_count_product hs β b hb hbalance]
  change 2 ^ s ∣ ∏ v : Fin V, deadlineBlockFactor s
    (∑ later : Fin V, if v ≤ later then (β later : ℤ) - b later else 0)
  have hsuffix := suffixExcess_eq_last (fun v => (β v : ℤ) - b v) last hlater
  apply hd.trans
  rw [← hsuffix]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ last)

end

end Permanents
