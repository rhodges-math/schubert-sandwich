import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Fixed-length binary counts

Binary functions on a finite interval represent witnesses of a prescribed length.
An integer discrepancy bounds the fraction of seeds with a nonzero discrepancy.
-/

namespace CubeCovers

open scoped BigOperators

/-- The accepted binary witnesses of a given length. -/
def acceptedBits (predicate : List Bool → Bool) (length : ℕ) :
    Finset (Fin length → Bool) :=
  Finset.univ.filter fun bits => predicate (List.ofFn bits) = true

/-- Acceptance is evaluation on the associated list of bits. -/
@[simp] theorem mem_acceptedBits (predicate : List Bool → Bool) (length : ℕ)
    (bits : Fin length → Bool) :
    bits ∈ acceptedBits predicate length ↔ predicate (List.ofFn bits) = true := by
  simp only [acceptedBits, Finset.mem_filter, Finset.mem_univ, true_and]

/-- A predicate recognizing one full bitstring accepts exactly that single binary witness. -/
theorem acceptedBits_singleton (length : ℕ) (bits : Fin length → Bool) :
    acceptedBits (fun input => decide (input = List.ofFn bits)) length = {bits} := by
  ext input
  simp only [mem_acceptedBits, decide_eq_true_eq, List.ofFn_inj, Finset.mem_singleton]

/-- The all-false full witness has exactly one accepted encoding at every length. -/
theorem card_acceptedBits_all_false (length : ℕ) :
    (acceptedBits (fun input => decide (input = List.replicate length false)) length).card = 1 := by
  rw [← List.ofFn_const length false, acceptedBits_singleton, Finset.card_singleton]

/-- A pointwise implication gives inclusion of the fixed-length witness sets. -/
theorem acceptedBits_subset {lower upper : List Bool → Bool}
    (hincluded : ∀ bits, lower bits = true → upper bits = true) (length : ℕ) :
    acceptedBits lower length ⊆ acceptedBits upper length := by
  intro bits hbits
  exact (mem_acceptedBits upper length bits).2
    (hincluded _ ((mem_acceptedBits lower length bits).1 hbits))

/-- The difference predicate accepts exactly the difference of the witness sets. -/
theorem acceptedBits_gap (lower upper : List Bool → Bool) (length : ℕ) :
    acceptedBits (fun bits => upper bits && !lower bits) length =
      acceptedBits upper length \ acceptedBits lower length := by
  ext bits
  simp only [mem_acceptedBits, Bool.and_eq_true, Bool.not_eq_true',
    Finset.mem_sdiff, Bool.not_eq_true]

/-- The count of the difference predicate is the difference of the two counts. -/
theorem card_acceptedBits_gap {lower upper : List Bool → Bool}
    (hincluded : ∀ bits, lower bits = true → upper bits = true) (length : ℕ) :
    (acceptedBits (fun bits => upper bits && !lower bits) length).card =
      (acceptedBits upper length).card - (acceptedBits lower length).card := by
  rw [acceptedBits_gap, Finset.card_sdiff_of_subset (acceptedBits_subset hincluded length)]

/-- There are exactly `2^length` binary witnesses of length `length`. -/
theorem card_binary_functions (length : ℕ) :
    Fintype.card (Fin length → Bool) = 2 ^ length := by
  rw [Fintype.card_pi_const, Fintype.card_bool]

/-- The fraction of seeds with positive integer discrepancy is bounded by its average. -/
theorem positive_fraction_le_average {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {ι : Type*} [Fintype ι]
    (gap : ι → ℕ) :
    ((Finset.univ.filter fun seed => 0 < gap seed).card : 𝕜) /
        (Fintype.card ι : 𝕜) ≤
      (∑ seed, (gap seed : 𝕜)) / (Fintype.card ι : 𝕜) := by
  have hcount : (Finset.univ.filter fun seed => 0 < gap seed).card ≤ ∑ seed, gap seed := by
    calc
      (Finset.univ.filter fun seed => 0 < gap seed).card =
          ∑ seed ∈ Finset.univ.filter (fun seed => 0 < gap seed), 1 := by
            simp
      _ ≤ ∑ seed ∈ Finset.univ.filter (fun seed => 0 < gap seed), gap seed :=
        Finset.sum_le_sum fun seed hseed => (Finset.mem_filter.1 hseed).2
      _ ≤ ∑ seed, gap seed :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by
          intro seed _ _
          exact Nat.zero_le _)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast hcount

/-- The fraction of seeds with zero discrepancy is at least one minus the average discrepancy. -/
theorem one_sub_average_le_zero_fraction {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {ι : Type*} [Fintype ι]
    [Nonempty ι] (gap : ι → ℕ) :
    1 - (∑ seed, (gap seed : 𝕜)) / (Fintype.card ι : 𝕜) ≤
      ((Finset.univ.filter fun seed => gap seed = 0).card : 𝕜) /
        (Fintype.card ι : 𝕜) := by
  have hparts :
      ((Finset.univ.filter fun seed => 0 < gap seed).card : 𝕜) +
          ((Finset.univ.filter fun seed => gap seed = 0).card : 𝕜) =
        (Fintype.card ι : 𝕜) := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun seed => 0 < gap seed)
    simp only [Nat.not_lt, Nat.le_zero, Finset.card_univ] at h
    exact_mod_cast h
  have hfractions :
      ((Finset.univ.filter fun seed => 0 < gap seed).card : 𝕜) /
          (Fintype.card ι : 𝕜) +
        ((Finset.univ.filter fun seed => gap seed = 0).card : 𝕜) /
          (Fintype.card ι : 𝕜) = 1 := by
    rw [← add_div, hparts, div_self (by positivity)]
  linarith [positive_fraction_le_average (𝕜 := 𝕜) gap]

/-- If two finite counts bound a number and their difference is empty, both equal that number. -/
theorem counts_eq_of_gap_zero {ι : Type*} [DecidableEq ι] {lower upper : Finset ι}
    {c : ℕ} (hincluded : lower ⊆ upper) (hlower : lower.card ≤ c)
    (hupper : c ≤ upper.card) (hgap : (upper \ lower).card = 0) :
    lower.card = c ∧ upper.card = c := by
  have hdiff : upper.card - lower.card = 0 :=
    (Finset.card_sdiff_of_subset hincluded).symm.trans hgap
  have hsame : upper.card = lower.card :=
    le_antisymm (Nat.sub_eq_zero_iff_le.mp hdiff) (Finset.card_mono hincluded)
  have hequal : lower.card = c := le_antisymm hlower (hsame ▸ hupper)
  exact ⟨hequal, hsame.trans hequal⟩

/-- Both witness counts equal the bounded integer with frequency at least one minus the mean gap. -/
theorem one_sub_gap_average_le_equality_fraction {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {ι α : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq α] (lower upper : ι → Finset α) (c : ℕ)
    (hincluded : ∀ i, lower i ⊆ upper i) (hlower : ∀ i, (lower i).card ≤ c)
    (hupper : ∀ i, c ≤ (upper i).card) :
    1 - (∑ i, (((upper i \ lower i).card : ℕ) : 𝕜)) / (Fintype.card ι : 𝕜) ≤
      (((Finset.univ : Finset ι).filter (fun i =>
        (lower i).card = c ∧ (upper i).card = c)).card : 𝕜) / (Fintype.card ι : 𝕜) := by
  let gap : ι → ℕ := fun i => (upper i \ lower i).card
  have hzero := one_sub_average_le_zero_fraction (𝕜 := 𝕜) gap
  have hsubset : (Finset.univ.filter fun i => gap i = 0) ⊆
      ((Finset.univ : Finset ι).filter fun i => (lower i).card = c ∧ (upper i).card = c) := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      counts_eq_of_gap_zero (hincluded i) (hlower i) (hupper i) (Finset.mem_filter.mp hi).2⟩
  have hcard : (((Finset.univ.filter fun i => gap i = 0).card : ℕ) : 𝕜) ≤
      (((Finset.univ : Finset ι).filter fun i =>
        (lower i).card = c ∧ (upper i).card = c).card : 𝕜) := by
    exact_mod_cast Finset.card_mono hsubset
  exact hzero.trans (div_le_div_of_nonneg_right hcard (Nat.cast_nonneg _))

end CubeCovers
