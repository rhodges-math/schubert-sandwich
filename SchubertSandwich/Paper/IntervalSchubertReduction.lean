import SchubertSandwich.SchubertIntersections.DivisorCoefficient
import SchubertSandwich.Paper.EmptyIntervalChain
import SchubertSandwich.Paper.IntervalChainCount
import SchubertSandwich.Paper.IntervalSchubertCode
import SchubertSandwich.RelativizedClasses.Metric

/-! # Interval permanents as individual Schubert queries -/

noncomputable section

namespace Sandwich

open Complexity Encodings Permanents RelativizedClasses SchubertIntersections
open IntervalEndpoints Schubert.FinPermutation
open scoped Classical

private theorem schubert_emptyRowTriple :
    schubert (hardnessTripleCode emptyRowTriple) = 0 := by
  let cuts : Fin 1 → Fin 2 := fun _ => 0
  have hsep : SeparatedMonkCuts (n := 3) cuts := by
    intro i j hij
    exact (lt_irrefl i (Subsingleton.elim j i ▸ hij)).elim
  have hmid : emptyRowTriple 1 = simpleCutProduct cuts := emptyRowTriple_middle
  change schubert (hardnessTripleCode emptyRowTriple) = _
  rw [hardnessTripleCode, schubertCoefficient_inputCode (by decide : 0 < 3) emptyRowTriple, hmid]
  exact (schubertCoefficient_eq_card_monkChain (n := 3) cuts hsep _ _).trans
    emptyRowTriple_chain_count

private theorem intervalSchubertQuery_correct {code : List Bool} (h : IntervalMatrixCode code) :
    schubert (intervalSchubertQuery code) = perm01 code := by
  have hk : 0 < matrixOrder code := h.2.1
  unfold perm01
  rw [ite_eq_left h.1]
  by_cases hrows : matrixRowsNonempty code
  · have hnonempty := (matrixRowsNonempty_iff code).mp hrows
    let ends := intervalEndpoints (matrixEntries code (matrixOrder code)) hnonempty
    rw [intervalSchubertQuery_of_rowsNonempty code h hnonempty, hardnessTripleCode,
      schubertCoefficient_inputCode (by omega : 0 < 4 * matrixOrder code)]
    change schubertCoefficient ends.initial (simpleCutProduct ends.cut) ends.target = _
    rw [schubertCoefficient_eq_card_monkChain ends.cut ends.cuts_separated]
    simpa only [← Nat.card_eq_fintype_card] using
      (permanent01_eq_card_intervalChains h.2.2 hnonempty).symm
  · rw [intervalSchubertQuery_of_emptyRow hrows, schubert_emptyRowTriple]
    have hnot := fun hh => hrows ((matrixRowsNonempty_iff code).mpr hh)
    obtain ⟨i, hi⟩ := not_forall.mp hnot
    symm
    apply permanent01_eq_zero_of_row _ i
    intro j
    cases e : matrixEntries code (matrixOrder code) i j
    · rfl
    · exact (hi ⟨j, e⟩).elim

private theorem intervalPermutations_balanced {k : ℕ} (ends : IntervalEndpoints k) :
    length ends.target = length ends.initial + length ends.simpleFactor := by
  have hpair : (List.ofFn ends.cut).Pairwise (fun a b => a.val + 1 + 1 ≤ b.val) := by
    apply List.pairwise_ofFn.mpr
    intro i j hij
    have h := ends.cuts_separated i j hij
    omega
  have h := SchubertPolynomial.length_spacedCutProduct (r := 1) (Or.inl rfl)
    (List.ofFn ends.cut) (fun cut _ => Nat.succ_le_succ (Nat.zero_le cut.val)) hpair
  change length ends.simpleFactor = 1 * (List.ofFn ends.cut).length at h
  rw [List.length_ofFn, one_mul] at h
  rw [ends.target_length, h]

/-- An interval matrix gives a balanced Monk query of rank at most four times its order. -/
theorem intervalSchubert_spec :
    intervalSchubertQuery ∈ FP ∧
      ∀ code, IntervalMatrixCode code →
        ∃ n : ℕ, ∃ triple : Fin 3 → Equiv.Perm (Fin n),
          n ≤ 4 * matrixOrder code ∧
          intervalSchubertQuery code = hardnessTripleCode triple ∧
          length (triple 2) = length (triple 0) + length (triple 1) ∧
          NonadjacentSchubertCode (intervalSchubertQuery code) ∧
          schubert (intervalSchubertQuery code) =
            schubertCoefficient (triple 0) (triple 1) (triple 2) ∧
          schubertCoefficient (triple 0) (triple 1) (triple 2) = perm01 code := by
  refine ⟨intervalSchubertQuery_mem_FP, fun code h => ?_⟩
  suffices ∃ n : ℕ, ∃ triple : Fin 3 → Equiv.Perm (Fin n),
      0 < n ∧ intervalSchubertQuery code = hardnessTripleCode triple ∧
        length (triple 2) = length (triple 0) + length (triple 1) by
    obtain ⟨n, triple, hn, hquery, hbal⟩ := this
    have hcoeff : schubert (intervalSchubertQuery code) =
        schubertCoefficient (triple 0) (triple 1) (triple 2) := by
      rw [hquery]
      exact schubertCoefficient_inputCode hn triple
    have hrank := intervalSchubertQuery_rank_le h
    rw [hquery, paperRank_hardnessTripleCode] at hrank
    exact ⟨n, triple, hrank, hquery, hbal, intervalSchubertQuery_nonadjacent code,
      hcoeff, hcoeff.symm.trans (intervalSchubertQuery_correct h)⟩
  by_cases hrows : matrixRowsNonempty code
  · have hk := h.2.1
    have hnonempty := (matrixRowsNonempty_iff code).mp hrows
    exact ⟨_, intervalPermutations (intervalEndpoints _ hnonempty), by omega,
      intervalSchubertQuery_of_rowsNonempty code h hnonempty,
      intervalPermutations_balanced (intervalEndpoints _ hnonempty)⟩
  · exact ⟨3, emptyRowTriple, by decide, intervalSchubertQuery_of_emptyRow hrows, by decide⟩

/-- The interval count equals one Schubert coefficient, including the fixed zero query. -/
theorem intervalSchubertQuery_eq (code : List Bool) :
    schubert (intervalSchubertQuery code) = intervalPerm01 code := by
  by_cases h : IntervalMatrixCode code
  · rw [intervalPerm01_of_mem h, intervalSchubertQuery_correct h]
  · rw [intervalPerm01_of_not_mem h, intervalSchubertQuery_of_invalid h,
      schubert_emptyRowTriple]

/-- The unreduced function has a parsimonious interval reduction through the same queries. -/
def intervalSchubertMetric : MetricReduction intervalPerm01 schubert :=
  MetricReduction.single intervalSchubertQuery intervalSchubertQuery_mem_FP
    intervalSchubertQuery_eq

/-- A single SchubertMonk query computes the interval permanent. -/
def intervalSchubertMetricReduction : MetricReduction intervalPerm01 schubertNonadj :=
  MetricReduction.single intervalSchubertQuery intervalSchubertQuery_mem_FP (fun code =>
    (schubertNonadj_of_mem (intervalSchubertQuery_nonadjacent code)).trans
      (intervalSchubertQuery_eq code))

end Sandwich
