import SchubertSandwich.Permanents.AllocationSlots
import SchubertSandwich.Permanents.Interval

/-! # The matrix with two labelled places per site

Each allowed site contributes two equal columns to the job matrix. Forgetting their order gives
an allocation, and the two possible orders at every site give the factor two to the number of sites.
-/

noncomputable section

namespace Permanents

open scoped Classical BigOperators

variable {J S : Type*} [Fintype J] [Fintype S] [DecidableEq J]

/-- A square job matrix whose columns enumerate the labelled places of the sites. -/
def labelledAllocationMatrix (allowed : J → S → Prop) (capacity : S → ℕ)
    (places : J ≃ (Σ s, Fin (capacity s))) : Matrix J J Bool :=
  fun job column => decide (allowed job (places column).1)

/-- Matching a job matrix is equivalent to matching jobs directly to labelled places. -/
def allocationMatrixMatchingEquiv (allowed : J → S → Prop) (capacity : S → ℕ)
    (places : J ≃ (Σ s, Fin (capacity s))) :
    PerfectMatching (labelledAllocationMatrix allowed capacity places) ≃
      SlotMatching allowed capacity where
  toFun matching := ⟨matching.val.trans places, fun j =>
    of_decide_eq_true (matching.property j)⟩
  invFun matching := ⟨matching.val.trans places.symm, fun j => by
    simpa only [labelledAllocationMatrix, Equiv.trans_apply, Equiv.apply_symm_apply,
      decide_eq_true_eq] using matching.property j⟩
  left_inv matching := by
    apply Subtype.ext
    apply Equiv.ext
    intro j
    exact places.symm_apply_apply (matching.val j)
  right_inv matching := by
    apply Subtype.ext
    apply Equiv.ext
    intro j
    exact places.apply_symm_apply (matching.val j)

/-- The labelled matrix counts allocations times the independent orders within each site. -/
theorem permanent01_labelledAllocationMatrix (allowed : J → S → Prop) (capacity : S → ℕ)
    (places : J ≃ (Σ s, Fin (capacity s))) :
    permanent01 (labelledAllocationMatrix allowed capacity places) =
      Nat.card (CapacityAllocation allowed capacity) * ∏ s, (capacity s).factorial := by
  have h := permanent01_eq_card (labelledAllocationMatrix allowed capacity places)
  rw [← Nat.card_eq_fintype_card] at h
  exact h.trans ((Nat.card_congr
    (allocationMatrixMatchingEquiv allowed capacity places)).trans (card_slotMatching _ _))

/-- The two places at each site in the usual consecutive column order. -/
def twoPlaceEquiv (m : ℕ) : Fin (2 * m) ≃ (Σ _ : Fin m, Fin 2) :=
  (finCongr (Nat.mul_comm 2 m)).trans
    (finProdFinEquiv.symm.trans (Equiv.sigmaEquivProd (Fin m) (Fin 2)).symm)

/-- A list of nonempty allowed intervals for twice as many labelled jobs as sites. -/
structure AllocationIntervals (m : ℕ) where
  /-- The first allowed site of each job. -/
  left : Fin (2 * m) → Fin m
  /-- The last allowed site of each job. -/
  right : Fin (2 * m) → Fin m
  /-- The first endpoint precedes the last. -/
  ordered : ∀ job, left job ≤ right job

namespace AllocationIntervals

variable {m : ℕ}

/-- An interval job may be placed at any site between its endpoints. -/
def allowed (a : AllocationIntervals m) (job : Fin (2 * m)) (site : Fin m) : Prop :=
  a.left job ≤ site ∧ site ≤ a.right job

/-- The allocations fill each site with an unordered pair of jobs. -/
abbrev Allocation (a : AllocationIntervals m) := CapacityAllocation a.allowed (fun _ => 2)

/-- The number of allocations of the labelled interval jobs. -/
def count (a : AllocationIntervals m) : ℕ := Nat.card a.Allocation

/-- Two consecutive columns at every allowed site form the square interval matrix. -/
def matrix (a : AllocationIntervals m) : Matrix (Fin (2 * m)) (Fin (2 * m)) Bool :=
  labelledAllocationMatrix a.allowed (fun _ => 2) (twoPlaceEquiv m)

/-- The matrix permanent is two to the number of sites times the allocation count. -/
theorem permanent_eq (a : AllocationIntervals m) : permanent01 a.matrix = 2 ^ m * a.count := by
  rw [matrix, permanent01_labelledAllocationMatrix]
  simp only [Nat.factorial_two, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact Nat.mul_comm _ _

/-- The site of a column is its quotient by two. -/
theorem column_site (column : Fin (2 * m)) :
    ((twoPlaceEquiv m column).1).val = column.val / 2 := rfl

/-- Matrix entries are the doubled interval endpoints in consecutive column order. -/
theorem matrix_apply (a : AllocationIntervals m) (job column : Fin (2 * m)) :
    a.matrix job column =
      decide ((a.left job).val ≤ column.val / 2 ∧ column.val / 2 ≤ (a.right job).val) := by
  simp only [matrix, labelledAllocationMatrix, allowed, Fin.le_def, column_site]

/-- Doubling the site columns preserves the interval support of each job row. -/
theorem isIntervalMatrix (a : AllocationIntervals m) : IsIntervalMatrix a.matrix := by
  intro job c₁ c₂ c₃ h₁₂ h₂₃ h₁ h₃
  rw [matrix_apply, decide_eq_true_eq] at h₁ h₃ ⊢
  exact ⟨h₁.1.trans (Nat.div_le_div_right h₁₂),
    (Nat.div_le_div_right h₂₃).trans h₃.2⟩

/-- Each job gets both columns of every allowed site. Forgetting the labels gives an allocation. -/
theorem labeledPlaces_spec (a : AllocationIntervals m) :
    (∀ job column, a.matrix job column =
      decide ((a.left job).val ≤ column.val / 2 ∧ column.val / 2 ≤ (a.right job).val)) ∧
    IsIntervalMatrix a.matrix ∧
    Nonempty (PerfectMatching a.matrix ≃
      Σ allocation : a.Allocation, ∀ site : Fin m,
        {job // allocation.val job = site} ≃ Fin 2) :=
  ⟨a.matrix_apply, a.isIntervalMatrix, ⟨
    (allocationMatrixMatchingEquiv a.allowed (fun _ => 2) (twoPlaceEquiv m)).trans
      (slotMatchingEquiv a.allowed (fun _ => 2))⟩⟩

end AllocationIntervals

/-- An interval allocation satisfies each inclusive interval and each site capacity. -/
theorem intervalAllocations_spec {J S : ℕ} (left right : Fin J → Fin S)
    (capacity : Fin S → ℕ) (assignment : Fin J → Fin S) :
    (∃ a : CapacityAllocation (fun j p => left j ≤ p ∧ p ≤ right j) capacity,
      a.val = assignment) ↔
    (∀ j, left j ≤ assignment j ∧ assignment j ≤ right j) ∧
      ∀ p, Nat.card {j // assignment j = p} = capacity p := by
  constructor
  · rintro ⟨⟨a, h⟩, rfl⟩
    exact h
  · intro h
    exact ⟨⟨assignment, h⟩, rfl⟩

end Permanents
