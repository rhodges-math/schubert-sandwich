import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Readout.SpecializedReadProjection
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.Stable.SignTable
import Mathlib.Data.Fin.Rev

/-! # Descending pivot ranks and the exact symbolic degree list -/

namespace RelativizedClasses

open PolynomialSystems Polynomial

/-- A pivot rank is a stable rank among candidate degrees in descending order. -/
def sturmRankDegrees {N : ℕ} (flags : Fin N → Bool) : List ℕ :=
  (stableIndices flags).map fun j => j.rev.val

private theorem sturmReverseDegreeList (N : ℕ) :
    List.ofFn (fun j : Fin N => j.rev.val) = (List.range N).reverse := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_reverse, List.length_range]
  intro i hl hr
  rw [List.getElem_ofFn, List.getElem_reverse hr, List.getElem_range]
  change N - (i + 1) = (List.range N).length - 1 - i
  rw [List.length_range]
  omega

private theorem sturmFilterDescending {N m : ℕ} (h : m < N) (pass : ℕ → Bool) :
    ((List.range N).reverse.filter fun j => if j ≤ m then pass j else false) =
      (List.range (m + 1)).reverse.filter pass := by
  have hN : N = m + 1 + (N - (m + 1)) := by omega
  rw [hN, List.range_add, List.reverse_append, List.filter_append]
  have hHigh : (((List.range (N - (m + 1))).map (fun j => m + 1 + j)).reverse.filter
      fun j => if j ≤ m then pass j else false) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro j hj
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hj)
    simp only [ite_eq_right (show ¬ m + 1 + k ≤ m by omega), Bool.false_eq_true, not_false_eq_true]
  have hLow : ((List.range (m + 1)).reverse.filter fun j => if j ≤ m then pass j else false) =
      (List.range (m + 1)).reverse.filter pass := by
    apply List.filter_congr
    intro j hj
    exact ite_eq_left (Nat.le_of_lt_succ (List.mem_range.mp (List.mem_reverse.mp hj)))
  rw [hHigh, List.nil_append, hLow]

/-- The pivot detector selects exactly the degree list used in the endpoint theorem. -/
theorem sturmRankDegrees_spec {R : Type*} [CommRing R] (f : R →+* ℝ) (a b : SymbolicSturmRow R)
    (ha : f a.denominator ≠ 0) (hb : f b.denominator ≠ 0) {N : ℕ}
    (h : (a.specialize f).natDegree < N) :
    let p := a.specialize f
    let r := b.specialize f
    let test := fun j => (evaluationSign (f (a.pivotTest b p.natDegree r.natDegree j))).isSome
    let flags := fun j : Fin N => if j.rev.val ≤ p.natDegree then test j.rev.val else false
    sturmRankDegrees flags = sturmDegreeList p r := by
  intro p r test flags
  have hF : sturmRankDegrees flags =
      (List.ofFn (fun j : Fin N => j.rev.val)).filter (fun j => if j ≤ p.natDegree then test j
        else false) := by
    rw [sturmRankDegrees, stableIndices, show List.ofFn (fun j : Fin N => j.rev.val) =
      (List.ofFn id).map (fun j : Fin N => j.rev.val) by
        rw [List.map_ofFn]
        rfl, List.filter_map]
    rfl
  rw [hF, sturmReverseDegreeList, sturmFilterDescending h]
  exact SymbolicSturmRow.scanPivots_spec f a b ha hb

/-- At an active rank, the physical rank mask selects a single earlier degree slot. -/
theorem sturmRankMask_active {q : ℕ} (flags : Fin (2 ^ q) → Bool) (rank : Fin (2 ^ q))
    (hRank : rank.val < (stableIndices flags).length) (j : Fin (2 ^ q)) :
    (rankMatchingSchedule q).circuit.eval flags ⟨rank.val * 2 ^ q + j.val, block_address_lt
      rank j⟩ =
      decide (j = (stableIndices flags)[rank.val]'hRank) := by
  rw [rankMatchingSchedule_eval]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨hj, hk⟩
    have he := prefixFlagCount_getD id flags j hk (0 : Fin (2 ^ q))
    change (stableIndices flags).getD (prefixFlagCount flags j) 0 = j at he
    rw [hj, List.getD_eq_getElem _ _ hRank] at he
    exact he.symm
  · intro hj
    obtain ⟨k, hk, hp, hcount⟩ := exists_source_of_filterIndex flags (List.ofFn id) rank.val hRank
    let source : Fin (2 ^ q) := ⟨k, by simpa only [List.length_ofFn] using hk⟩
    have pass : flags source = true := by simpa only [source, List.getElem_ofFn, id_eq] using hp
    have hPrefix : prefixFlagCount flags source = rank.val :=
      (prefixFlagCount_of_predicate id flags source).trans hcount
    have e := prefixFlagCount_getD id flags source pass (0 : Fin (2 ^ q))
    change (stableIndices flags).getD (prefixFlagCount flags source) 0 = source at e
    rw [hPrefix, List.getD_eq_getElem _ _ hRank] at e
    rw [hj, e]
    exact ⟨hPrefix, pass⟩

end RelativizedClasses
