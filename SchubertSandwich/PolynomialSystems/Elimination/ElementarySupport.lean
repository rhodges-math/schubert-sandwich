import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card

/-! # The highest nonzero elementary symmetric function detects support size -/

namespace PolynomialSystems

open scoped Classical

variable {ι K : Type*} [Fintype ι] [CommSemiring K]

/-- The elementary symmetric function of a specified degree in a finite vector. -/
noncomputable def elementaryOfCoordinates (x : ι → K) (ℓ : ℕ) : K :=
  ∑ A ∈ (Finset.univ : Finset ι).powersetCard ℓ, ∏ j ∈ A, x j

/-- At the size of the nonzero support, the elementary symmetric function is the
product of all nonzero entries. -/
theorem elementaryOfCoordinates_support (x : ι → K) :
    let A := Finset.univ.filter (fun i => x i ≠ 0)
    elementaryOfCoordinates x A.card = ∏ i ∈ A, x i := by
  classical
  let A := Finset.univ.filter (fun i => x i ≠ 0)
  change (∑ B ∈ (Finset.univ : Finset ι).powersetCard A.card, ∏ j ∈ B, x j) = _
  apply Finset.sum_eq_single_of_mem A (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩)
  intro B hB hBA
  have hc : B.card = A.card := (Finset.mem_powersetCard.mp hB).2
  have hsub : ¬ B ⊆ A := fun h => hBA (Finset.eq_of_subset_of_card_le h hc.ge)
  obtain ⟨i, hiB, hiA⟩ := Finset.not_subset.mp hsub
  have hzero : x i = 0 := by
    by_contra he
    exact hiA (Finset.mem_filter.mpr ⟨Finset.mem_univ i, he⟩)
  exact Finset.prod_eq_zero hiB hzero

/-- If every elementary symmetric function above order `k` vanishes, at most `k`
coordinates are nonzero. -/
theorem card_nonzero_le_of_elementary_zero [IsDomain K] (x : ι → K) (k : ℕ)
    (hzero : ∀ ℓ, k < ℓ → ℓ ≤ Fintype.card ι → elementaryOfCoordinates x ℓ = 0) :
    (Finset.univ.filter (fun i => x i ≠ 0)).card ≤ k := by
  classical
  let A := Finset.univ.filter (fun i => x i ≠ 0)
  change A.card ≤ k
  by_contra! h
  have he := elementaryOfCoordinates_support x
  change elementaryOfCoordinates x A.card = ∏ i ∈ A, x i at he
  have hn : (∏ i ∈ A, x i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi => (Finset.mem_filter.mp hi).2
  exact hn (he.symm.trans (hzero A.card h (Finset.card_le_univ _)))

end PolynomialSystems
