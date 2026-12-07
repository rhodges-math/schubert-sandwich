import SchubertSandwich.Encodings.PermutationCodeWrite
import SchubertSandwich.Paper.HardnessTripleCode
import SchubertSandwich.Paper.IntervalSimpleCode
import SchubertSandwich.Paper.IntervalValueCode

/-! # Writing the Schubert query for an interval matrix -/

noncomputable section

namespace Sandwich

open Complexity Encodings LinearProgramming Permanents IntervalEndpoints
open scoped Classical

/-- Every row of the encoded matrix has an allowed column. -/
def matrixRowsNonempty (code : List Bool) : Prop :=
  ∀ i < matrixOrder code, matrixRowFirst code i < matrixOrder code

/-- The encoded test for empty rows is polynomial-time. -/
theorem matrixRowsNonempty_fpPred : FPPred matrixRowsNonempty := by
  have hfirst := matrixRowFirst_unary pairFst_mem_FP UnaryFn.index
  have hrank := matrixOrder_unary.comp pairFst_mem_FP
  refine (FPPred.forall_lt matrixOrder_unary (FPPred.lt hfirst hrank)).of_iff fun code => ?_
  simp only [matrixRowsNonempty, pairFst_pair, pairSnd_pair, List.length_replicate]

/-- The encoded nonempty-row test says exactly that every typed row has a true entry. -/
theorem matrixRowsNonempty_iff (code : List Bool) :
    matrixRowsNonempty code ↔
      ∀ i, ∃ j, matrixEntries code (matrixOrder code) i j = true := by
  constructor
  · intro h i
    obtain ⟨j, hj, hentry⟩ := firstIdx_lt_iff.mp (h i.val i.isLt)
    exact ⟨⟨j, hj⟩, hentry⟩
  · intro h i hi
    obtain ⟨j, hentry⟩ := h ⟨i, hi⟩
    exact firstIdx_lt_iff.mpr ⟨j.val, j.isLt, hentry⟩

/-- The fixed rank-three triple used for a matrix with an empty row. -/
def emptyRowTriple : Fin 3 → Equiv.Perm (Fin 3) :=
  ![Equiv.swap 0 1, Equiv.swap 0 1, Equiv.swap 0 2 * Equiv.swap 0 1]

/-- The fixed triple has the permitted simple reflection as its middle factor. -/
theorem emptyRowTriple_nonadjacent : IsNonadjacentSimpleProduct (emptyRowTriple 1) :=
  ⟨[0], List.pairwise_singleton _ _, rfl⟩

/-- The three permutations of the scan for a matrix with nonempty rows. -/
def intervalPermutations {k : ℕ} (ends : IntervalEndpoints k) : Fin 3 → Equiv.Perm (Fin (4 * k)) :=
  ![ends.initial, ends.simpleFactor, ends.target]

private def intervalQueryOfNonemptyRows (code : List Bool) : List Bool :=
  let rank := 4 * matrixOrder code
  permutationCode rank ((List.range rank).map fun i => intervalInitialValue code i + 1)
    ((List.range rank).map fun i => intervalSimpleValue code i + 1)
    ((List.range rank).map fun i => intervalTargetValue code i + 1)

private theorem intervalQueryOfNonemptyRows_mem_FP : intervalQueryOfNonemptyRows ∈ FP := by
  have hrank := (UnaryFn.const 4).mul matrixOrder_unary
  have hu := intervalInitialValue_unary pairFst_mem_FP UnaryFn.index
  have hv := intervalSimpleValue_unary pairFst_mem_FP UnaryFn.index
  have hw := intervalTargetValue_unary pairFst_mem_FP UnaryFn.index
  exact permutationCode_mem_FP hrank (hu.add (UnaryFn.const 1))
    (hv.add (UnaryFn.const 1)) (hw.add (UnaryFn.const 1))

/-- Write the scanned triple on a valid matrix with nonempty rows, and the fixed zero query
on invalid encodings or matrices with an empty row. -/
def intervalSchubertQuery (code : List Bool) : List Bool :=
  if IntervalMatrixCode code ∧ matrixRowsNonempty code then intervalQueryOfNonemptyRows code
  else hardnessTripleCode emptyRowTriple

/-- Constructing the Schubert query uses deterministic polynomial time. -/
theorem intervalSchubertQuery_mem_FP : intervalSchubertQuery ∈ FP :=
  FPPred.ite_mem_FP (intervalMatrixCode_fpPred.and matrixRowsNonempty_fpPred)
    intervalQueryOfNonemptyRows_mem_FP
    (constFn_mem_FP (hardnessTripleCode emptyRowTriple))

private theorem map_range_eq_ofFn_of_eq {n : ℕ} (a : ℕ → ℕ) (b : Fin n → ℕ)
    (h : ∀ i : Fin n, a i.val = b i) : (List.range n).map a = List.ofFn b := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_ofFn]
  · intro i hi hj
    have hbound : i < n := by simpa only [List.length_ofFn] using hj
    simpa only [List.getElem_map, List.getElem_range, List.getElem_ofFn] using h ⟨i, hbound⟩

/-- On matrices with nonempty rows the writer produces exactly the scanned permutations. -/
theorem intervalSchubertQuery_of_rowsNonempty (code : List Bool)
    (h : IntervalMatrixCode code)
    (hnonempty : ∀ i, ∃ j, matrixEntries code (matrixOrder code) i j = true) :
    intervalSchubertQuery code =
      hardnessTripleCode (intervalPermutations (intervalEndpoints
        (matrixEntries code (matrixOrder code)) hnonempty)) := by
  have hrows := (matrixRowsNonempty_iff code).mpr hnonempty
  unfold intervalSchubertQuery
  rw [ite_eq_left (And.intro h hrows)]
  simp only [intervalQueryOfNonemptyRows, hardnessTripleCode]
  let ends := intervalEndpoints (matrixEntries code (matrixOrder code)) hnonempty
  have hu := map_range_eq_ofFn_of_eq (fun i => intervalInitialValue code i + 1)
    (fun i => (ends.initial i).val + 1) (fun i =>
      congrArg (· + 1) (intervalInitialValue_eq_initial code hnonempty i))
  have hv := map_range_eq_ofFn_of_eq (fun i => intervalSimpleValue code i + 1)
    (fun i => (ends.simpleFactor i).val + 1) (fun i =>
      congrArg (· + 1) (intervalSimpleValue_eq_simpleFactor code hnonempty i))
  have hw := map_range_eq_ofFn_of_eq (fun i => intervalTargetValue code i + 1)
    (fun i => (ends.target i).val + 1) (fun i =>
      congrArg (· + 1) (intervalTargetValue_eq_target code hnonempty i))
  rw [hu, hv, hw]
  rfl

/-- On a matrix with an empty row the writer uses the fixed rank-three triple. -/
theorem intervalSchubertQuery_of_emptyRow {code : List Bool} (h : ¬matrixRowsNonempty code) :
    intervalSchubertQuery code = hardnessTripleCode emptyRowTriple := by
  unfold intervalSchubertQuery
  exact ite_eq_right (h ∘ And.right)

/-- On a string outside the interval domain the writer also makes the fixed query. -/
theorem intervalSchubertQuery_of_invalid {code : List Bool} (h : ¬IntervalMatrixCode code) :
    intervalSchubertQuery code = hardnessTripleCode emptyRowTriple := by
  unfold intervalSchubertQuery
  exact ite_eq_right (h ∘ And.left)

/-- Every query has the required middle factor. -/
theorem intervalSchubertQuery_nonadjacent (code : List Bool) :
    NonadjacentSchubertCode (intervalSchubertQuery code) := by
  by_cases h : IntervalMatrixCode code
  · by_cases hrows : matrixRowsNonempty code
    · have hnonempty := (matrixRowsNonempty_iff code).mp hrows
      rw [intervalSchubertQuery_of_rowsNonempty code h hnonempty]
      have hk := h.2.1
      let ends := intervalEndpoints (matrixEntries code (matrixOrder code)) hnonempty
      exact hardnessTripleCode_nonadjacent (by omega) _ ends.simpleFactor_isNonadjacent
    · rw [intervalSchubertQuery_of_emptyRow hrows]
      exact hardnessTripleCode_nonadjacent (by decide) _ emptyRowTriple_nonadjacent
  · rw [intervalSchubertQuery_of_invalid h]
    exact hardnessTripleCode_nonadjacent (by decide) _ emptyRowTriple_nonadjacent

/-- The rank of the query is no greater than four times the interval dimension. -/
theorem intervalSchubertQuery_rank_le {code : List Bool} (h : IntervalMatrixCode code) :
    paperRank (intervalSchubertQuery code) ≤ 4 * matrixOrder code := by
  by_cases hrows : matrixRowsNonempty code
  · rw [intervalSchubertQuery_of_rowsNonempty code h ((matrixRowsNonempty_iff code).mp hrows),
      paperRank_hardnessTripleCode]
  · rw [intervalSchubertQuery_of_emptyRow hrows, paperRank_hardnessTripleCode]
    have hk := h.2.1
    omega

end Sandwich
