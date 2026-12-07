import SchubertSandwich.Paper.IntervalPermutations
import SchubertSandwich.SchubertIntersections.TranspositionValues
import SchubertSandwich.SchubertIntersections.MonkAdjacentValues

/-! # From interval matchings to crossing chains

A matching assigns one row to every cut. Its transpositions act on disjoint endpoint
pairs. At each use they exchange the consecutive increasing values of that row.
-/

noncomputable section

namespace Sandwich.IntervalEndpoints

open SchubertIntersections
open Permanents
open Schubert.FinPermutation

/-- A cut uses the endpoint pair of the row matched to its column. -/
def matchingEdges {k : ℕ} (ends : IntervalEndpoints k) (matching : Equiv.Perm (Fin k))
    (column : Fin k) : Fin (4 * k) × Fin (4 * k) :=
  (ends.rowEndpoint (matching.symm column, false), ends.rowEndpoint (matching.symm column, true))

private theorem matchingEndpoints_apply {k : ℕ} (ends : IntervalEndpoints k)
    (matching : Equiv.Perm (Fin k)) (j : Fin k) (b : Bool) :
    transpositionEndpoint (ends.matchingEdges matching) (j, b) =
      ends.rowEndpoint (matching.symm j, b) := by
  cases b <;> rfl

private theorem matchingEndpoints_injective {k : ℕ} (ends : IntervalEndpoints k)
    (matching : Equiv.Perm (Fin k)) :
    Function.Injective (transpositionEndpoint (ends.matchingEdges matching)) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  rw [ends.matchingEndpoints_apply, ends.matchingEndpoints_apply] at h
  obtain ⟨hcol, hbool⟩ := Prod.mk.inj (ends.rowEndpoint_injective h)
  exact Prod.ext (matching.symm.injective hcol) hbool

private theorem matchingEdges_endpoint {k : ℕ} (ends : IntervalEndpoints k)
    (matching : Equiv.Perm (Fin k)) :
    monkPathVertex ends.initial (ends.matchingEdges matching) k = ends.target := by
  apply Equiv.ext
  intro p
  obtain ⟨p, rfl⟩ := ends.eventNumbering.surjective p
  change monkPathVertex ends.initial (ends.matchingEdges matching) k (ends.eventPosition p) =
    ends.target (ends.eventPosition p)
  rcases p with ⟨row, b⟩ | slot
  · let j := matching row
    have h := monkPathVertex_apply_used ends.initial (ends.matchingEdges matching)
      (ends.matchingEndpoints_injective matching) j b k j.isLt le_rfl
    rw [ends.matchingEndpoints_apply, ends.matchingEndpoints_apply,
      show matching.symm j = row from matching.symm_apply_apply row] at h
    exact h.trans (ends.target_rowEndpoint (row, b)).symm
  · rw [ends.target_dummy]
    apply monkPathVertex_apply_untouched ends.initial _ _ k le_rfl
    intro j _ b h
    rw [ends.matchingEndpoints_apply] at h
    have hevent := ends.eventNumbering.injective
      (show ends.eventNumbering (.inr slot) =
        ends.eventNumbering (.inl (matching.symm j, b)) from h)
    cases hevent

private theorem matchingEdges_upward {k : ℕ} (ends : IntervalEndpoints k)
    (matching : Equiv.Perm (Fin k)) (j : Fin k) :
    let edges := ends.matchingEdges matching
    length (monkPathVertex ends.initial edges j.val * Equiv.swap (edges j).1 (edges j).2) =
      length (monkPathVertex ends.initial edges j.val) + 1 := by
  let edges := ends.matchingEdges matching
  let row := matching.symm j
  have hprev (b : Bool) :
      monkPathVertex ends.initial edges j.val (ends.rowEndpoint (row, b)) =
        ends.initial (ends.rowEndpoint (row, b)) := by
    apply monkPathVertex_apply_untouched ends.initial edges _ j.val j.isLt.le
    intro i hi c heq
    rw [ends.matchingEndpoints_apply] at heq
    have hrow := congrArg Prod.fst (ends.rowEndpoint_injective heq)
    have he := matching.symm.injective hrow
    subst i
    exact (Nat.lt_irrefl j.val) hi
  have hvalues : (monkPathVertex ends.initial edges j.val (edges j).2).val =
      (monkPathVertex ends.initial edges j.val (edges j).1).val + 1 := by
    change (monkPathVertex ends.initial edges j.val (ends.rowEndpoint (row, true))).val =
      (monkPathVertex ends.initial edges j.val (ends.rowEndpoint (row, false))).val + 1
    rw [hprev true, hprev false]
    exact ends.initial_endpoints_adjacent row
  exact length_mul_swap_of_adjacent_values _ _ _ (ends.opening_position_lt_closing row) hvalues

/-- Applying all row swaps raises inversion length by the number of rows. -/
theorem target_length {k : ℕ} (ends : IntervalEndpoints k) :
    length ends.target = length ends.initial + k := by
  let matching : Equiv.Perm (Fin k) := 1
  have hlength (j : ℕ) (hj : j ≤ k) :
      length (monkPathVertex ends.initial (ends.matchingEdges matching) j) =
        length ends.initial + j := by
    induction j with
    | zero => rw [monkPathVertex_zero, Nat.add_zero]
    | succ j ih =>
      rw [monkPathVertex_succ _ _ ⟨j, Nat.lt_of_succ_le hj⟩,
        ends.matchingEdges_upward matching ⟨j, Nat.lt_of_succ_le hj⟩,
        ih (Nat.le_of_succ_le hj), Nat.add_assoc]
  rw [← ends.matchingEdges_endpoint matching]
  exact hlength k le_rfl

/-- Every perfect matching specifies one saturated crossing chain at the scanned cuts. -/
theorem matchingEdges_chain {k : ℕ} {A : Matrix (Fin k) (Fin k) Bool}
    (hinterval : IsIntervalMatrix A) (hnonempty : ∀ i, ∃ j, A i j = true)
    (matching : PerfectMatching A) :
    let ends := intervalEndpoints A hnonempty
    MonkChain ends.cut ends.initial ends.target (ends.matchingEdges matching.val) := by
  let ends := intervalEndpoints A hnonempty
  let edges := ends.matchingEdges matching.val
  change MonkChain ends.cut ends.initial ends.target edges
  refine ⟨ends.matchingEdges_endpoint _, ?_⟩
  intro j
  let row := matching.val.symm j
  have hallowed : A row j = true := by
    simpa only [row, Equiv.apply_symm_apply] using matching.property row
  have hcross := (ends.endpoints_cross_cut_iff row j).mpr
    ((intervalEndpoints_iff hinterval hnonempty row j).mp hallowed)
  exact ⟨ends.opening_position_lt_closing row, hcross.1, hcross.2,
    ends.matchingEdges_upward matching.val j⟩

end Sandwich.IntervalEndpoints
