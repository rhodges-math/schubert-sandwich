import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Lean.Elab.Tactic.Omega

/-! # Deleting redundant rows from a sign-query matrix

Rows are selected exactly at the increases in rank of their prefixes.
Thus the basis can be read from independent rank computations on all
prefixes. The same selected rows suffice after column compression.
-/

namespace PolynomialSystems

open Matrix Submodule

variable {m n : ℕ}

private def rowPrefix (m k : ℕ) : Set (Fin m) := { i | i.val < k }

private def prefixSpan (A : Matrix (Fin m) (Fin n) ℚ) (k : ℕ) : Submodule ℚ (Fin n → ℚ) :=
  span ℚ (A.row '' rowPrefix m k)

/-- Pad the prefix to the original matrix size so all rank tests use one format. -/
def queryPrefixMatrix (A : Matrix (Fin m) (Fin n) ℚ) (k : ℕ) : Matrix (Fin m) (Fin n) ℚ :=
  Matrix.of fun i j => if i.val < k then A i j else 0

private theorem queryPrefixMatrix_rank (A : Matrix (Fin m) (Fin n) ℚ) (k : ℕ) :
    (queryPrefixMatrix A k).rank = Module.finrank ℚ (prefixSpan A k) := by
  have hRow (i : Fin m) : (queryPrefixMatrix A k).row i = if i.val < k then A.row i else 0 := by
    funext j
    by_cases h : i.val < k <;> simp [queryPrefixMatrix, Matrix.row, h]
  rw [Matrix.rank_eq_finrank_span_row]
  have he : span ℚ (Set.range (queryPrefixMatrix A k).row) = prefixSpan A k := by
    apply le_antisymm
    · apply span_le.mpr
      rintro x ⟨i, rfl⟩
      rw [hRow]
      split
      · rename_i h
        exact subset_span ⟨i, h, rfl⟩
      · exact Submodule.zero_mem _
    · apply span_le.mpr
      rintro x ⟨i, hi, rfl⟩
      have h : i.val < k := hi
      apply subset_span
      exact ⟨i, (hRow i).trans (ite_eq_left h)⟩
  rw [he]

private theorem rowPrefix_succ {k : ℕ} (hk : k < m) :
    rowPrefix m (k + 1) = insert ⟨k, hk⟩ (rowPrefix m k) := by
  ext i
  simp [rowPrefix, Fin.ext_iff]
  omega

/-- A row is retained when the rank increases at that row. -/
noncomputable def retainQueryRow (A : Matrix (Fin m) (Fin n) ℚ) (i : Fin m) : Prop :=
  Module.finrank ℚ (prefixSpan A i.val) < Module.finrank ℚ (prefixSpan A (i.val + 1))

/-- The row flag is obtained by two independently computed padded ranks. -/
theorem retainQueryRow_iff_queryPrefixRank (A : Matrix (Fin m) (Fin n) ℚ) (i : Fin m) :
    retainQueryRow A i ↔ (queryPrefixMatrix A i.val).rank < (queryPrefixMatrix A (i.val +
      1)).rank := by
  rw [retainQueryRow, queryPrefixMatrix_rank, queryPrefixMatrix_rank]

private theorem retainQueryRow_iff (A : Matrix (Fin m) (Fin n) ℚ) (i : Fin m) :
    retainQueryRow A i ↔ A.row i ∉ prefixSpan A i.val := by
  have hspan : prefixSpan A (i.val + 1) =
      span ℚ (insert (A.row i) (A.row '' rowPrefix m i.val)) := by
    rw [prefixSpan, rowPrefix_succ i.isLt, Set.image_insert_eq]
  constructor
  · intro h hmem
    rw [retainQueryRow, hspan, span_insert_eq_span hmem] at h
    exact (Nat.lt_irrefl _) h
  · intro h
    apply Submodule.finrank_lt_finrank_of_lt
    rw [lt_iff_le_and_ne, hspan]
    refine ⟨span_mono (Set.subset_insert _ _), fun heq => h ?_⟩
    rw [heq]
    exact subset_span (Set.mem_insert _ _)

private def retainedPrefix (A : Matrix (Fin m) (Fin n) ℚ) (k : ℕ) : Set (Fin m) :=
  { i | i.val < k ∧ retainQueryRow A i }

private theorem retainedPrefix_succ (A : Matrix (Fin m) (Fin n) ℚ) {k : ℕ} (hk : k < m)
    [Decidable (retainQueryRow A ⟨k, hk⟩)] :
    retainedPrefix A (k + 1) =
      if retainQueryRow A ⟨k, hk⟩ then insert ⟨k, hk⟩ (retainedPrefix A k)
      else retainedPrefix A k := by
  ext i
  by_cases hi : i = ⟨k, hk⟩
  · subst i
    by_cases h : retainQueryRow A ⟨k, hk⟩ <;> simp [retainedPrefix, h]
  · have hne : i.val ≠ k := fun hh => hi (Fin.ext hh)
    have hlt : i.val ≤ k ↔ i.val < k := by omega
    by_cases h : retainQueryRow A ⟨k, hk⟩ <;> simp [retainedPrefix, h, hlt, hi]

private theorem retainedPrefix_basis (A : Matrix (Fin m) (Fin n) ℚ) (k : ℕ) (hk : k ≤ m) :
    span ℚ (A.row '' retainedPrefix A k) = prefixSpan A k ∧
      LinearIndepOn ℚ A.row (retainedPrefix A k) := by
  classical
  induction k with
  | zero =>
    have h : retainedPrefix A 0 = ∅ := by simp [retainedPrefix]
    rw [h]
    exact ⟨by simp [prefixSpan, rowPrefix], linearIndepOn_empty ℚ A.row⟩
  | succ k ih =>
    have hlt : k < m := Nat.lt_of_succ_le hk
    obtain ⟨hspan, hind⟩ := ih hlt.le
    let i : Fin m := ⟨k, hlt⟩
    rw [retainedPrefix_succ A hlt]
    have hnext : prefixSpan A (k + 1) = span ℚ (insert (A.row i) (A.row '' rowPrefix m k)) := by
      rw [prefixSpan, rowPrefix_succ hlt, Set.image_insert_eq]
    rw [hnext]
    by_cases h : retainQueryRow A i
    · have ha : A.row i ∉ span ℚ (A.row '' retainedPrefix A k) := by
        rw [hspan]
        exact (retainQueryRow_iff A i).mp h
      rw [ite_eq_left h, Set.image_insert_eq, span_insert, span_insert, hspan]
      exact ⟨rfl, hind.insert ha⟩
    · have ha : A.row i ∈ prefixSpan A k := by
        by_contra hc
        exact h ((retainQueryRow_iff A i).mpr hc)
      rw [ite_eq_right h, hspan, span_insert_eq_span ha]
      exact ⟨rfl, hind⟩

/-- Deleting rows whose prefix has unchanged rank preserves the full row span. -/
theorem retainQueryRow_basis (A : Matrix (Fin m) (Fin n) ℚ) :
    span ℚ (A.row '' {i | retainQueryRow A i}) = span ℚ (Set.range A.row) ∧
      LinearIndepOn ℚ A.row {i | retainQueryRow A i} := by
  have hprefix : rowPrefix m m = Set.univ := by ext i; simp [rowPrefix]
  have hretain : retainedPrefix A m = {i | retainQueryRow A i} := by
    ext i
    simp [retainedPrefix]
  simpa only [hretain, prefixSpan, hprefix, Set.image_univ] using retainedPrefix_basis A m le_rfl

/-- The number of selected query rows is the matrix rank. -/
theorem card_retainQueryRow (A : Matrix (Fin m) (Fin n) ℚ) :
    Nat.card { i : Fin m // retainQueryRow A i } = A.rank := by
  classical
  obtain ⟨hspan, hind⟩ := retainQueryRow_basis A
  have hrange : Set.range (fun i : { i : Fin m // retainQueryRow A i } => A.row i) =
      A.row '' {i | retainQueryRow A i} := by ext v; simp
  rw [Nat.card_eq_fintype_card, A.rank_eq_finrank_span_row, ← hspan, ← hrange]
  exact linearIndependent_iff_card_eq_finrank_span.mp hind

/-- At full column rank there is one retained query for every column. -/
theorem card_retainQueryRow_eq_columns (A : Matrix (Fin m) (Fin n) ℚ)
    (hA : Function.Injective A.mulVec) :
    Nat.card { i : Fin m // retainQueryRow A i } = n := by
  rw [card_retainQueryRow, Matrix.rank, LinearMap.finrank_range_of_inj hA]
  simp

/-- Restricting to basis rows preserves full column rank. -/
theorem retainQueryRow_mulVec_injective (A : Matrix (Fin m) (Fin n) ℚ)
    (hA : Function.Injective A.mulVec) :
    letI : Fintype { i : Fin m // retainQueryRow A i } := Fintype.ofFinite _
    Function.Injective (A.submatrix (fun i : { i : Fin m // retainQueryRow A i } => i.val)
      id).mulVec := by
  classical
  intro x y heq
  let f : (Fin n → ℚ) →ₗ[ℚ] ℚ := (dotProductBilin ℚ ℚ).flip (x - y)
  have hrow : span ℚ (Set.range A.row) ≤ f.ker := by
    rw [← (retainQueryRow_basis A).1, span_le]
    rintro a ⟨i, hi, rfl⟩
    have h := congrFun heq ⟨i, hi⟩
    change (A.row i) ⬝ᵥ x = (A.row i) ⬝ᵥ y at h
    change A.row i ∈ f.ker
    apply LinearMap.mem_ker.mpr
    change (A.row i) ⬝ᵥ (x - y) = 0
    rw [dotProduct_sub, h, sub_self]
  apply hA
  funext i
  have hi := hrow (subset_span (Set.mem_range_self i))
  rw [LinearMap.mem_ker] at hi
  change (A.row i) ⬝ᵥ (x - y) = 0 at hi
  change A.row i ⬝ᵥ x = A.row i ⬝ᵥ y
  simpa only [dotProduct_sub, sub_eq_zero] using hi

end PolynomialSystems
