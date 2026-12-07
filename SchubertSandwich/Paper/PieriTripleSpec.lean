import SchubertSandwich.Paper.PieriTripleCodeCorrect
import SchubertSandwich.Paper.PieriConstructionInput
import SchubertSandwich.Paper.PieriCodeInput
import SchubertSandwich.Paper.PieriCoefficient

/-! # The encoded allocation-to-Pieri construction

The finite construction belongs to the single-cycle Pieri family. Its Schubert coefficient counts
the original interval allocations.
-/

noncomputable section

namespace Sandwich

open Complexity Permanents Encodings SchubertIntersections Schubert.FinPermutation

/-- The external Pieri query is restricted as prescribed and has the exact allocation count. -/
theorem pieriTripleCode_spec {m : ℕ} (a : AllocationIntervals m) (hm : 0 < m)
    (left right : ℕ → ℕ)
    (hread : ∀ job : Fin (2 * m),
      (left job.val, right job.val) = ((a.left job).val, (a.right job).val)) :
    SingleCyclePieriCode (pieriTripleCode m left right) ∧
      schubert (pieriTripleCode m left right) = a.count := by
  have hleft : ∀ job : Fin (2 * m), left job.val = (a.left job).val :=
    fun job => congrArg Prod.fst (hread job)
  have hright : ∀ job : Fin (2 * m), right job.val = (a.right job).val :=
    fun job => congrArg Prod.snd (hread job)
  rw [pieriTripleCode_code a left right hleft hright]
  let f : Fin 3 → Equiv.Perm (Fin (pieriRank m)) :=
    ![pieriInitial a, pieriColumnPermutation a, pieriTarget a]
  change SingleCyclePieriCode
      (permutationCode (pieriRank m) (List.ofFn fun i => (f 0 i).val + 1)
        (List.ofFn fun i => (f 1 i).val + 1) (List.ofFn fun i => (f 2 i).val + 1)) ∧
    schubert (permutationCode (pieriRank m) (List.ofFn fun i => (f 0 i).val + 1)
      (List.ofFn fun i => (f 1 i).val + 1) (List.ofFn fun i => (f 2 i).val + 1)) = a.count
  have hn : 0 < pieriRank m := by unfold pieriRank; omega
  constructor
  · exact singleCyclePieriCode_permutationCode hn f (pieriConstruction_singleCycle a hm)
  · exact (schubertCoefficient_inputCode hn f).trans (pieriCoefficient_eq_count a hm)

/-- Polynomial-time interval readers give a balanced single-cycle Pieri query with their count. -/
theorem pieriAllocationReduction_spec {M : List Bool → ℕ} {L R : List Bool → ℕ → ℕ}
    (hM : UnaryFn M) (hL : UnaryFn fun wire => L (pairFst wire) (pairSnd wire).length)
    (hR : UnaryFn fun wire => R (pairFst wire) (pairSnd wire).length) :
    (fun z => pieriTripleCode (M z) (L z) (R z)) ∈ FP ∧
    ∀ z (a : AllocationIntervals (M z)), 0 < M z →
      (∀ job : Fin (2 * M z),
        (L z job.val, R z job.val) = ((a.left job).val, (a.right job).val)) →
      length (pieriTarget a) = length (pieriInitial a) + length (pieriColumnPermutation a) ∧
      SingleCyclePieriCode (pieriTripleCode (M z) (L z) (R z)) ∧
      schubert (pieriTripleCode (M z) (L z) (R z)) =
        schubertCoefficient (pieriInitial a) (pieriColumnPermutation a) (pieriTarget a) ∧
      schubertCoefficient (pieriInitial a) (pieriColumnPermutation a) (pieriTarget a) =
        a.count := by
  refine ⟨pieriTripleCode_mem_FP hM hL hR, fun z a hm hread => ?_⟩
  obtain ⟨hc, hcount⟩ := pieriTripleCode_spec a hm (L z) (R z) hread
  have hcoeff := pieriCoefficient_eq_count a hm
  exact ⟨pieriCoefficient_balanced a, hc, hcount.trans hcoeff.symm, hcoeff⟩

end Sandwich
