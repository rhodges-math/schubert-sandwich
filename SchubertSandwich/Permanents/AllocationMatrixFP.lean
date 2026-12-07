import SchubertSandwich.Permanents.AllocationMatrix
import SchubertSandwich.Permanents.MatrixEncoding
import SchubertSandwich.Encodings.BitstringLists

/-! # Writing the two-place allocation matrix

The writer emits twice the number of sites as its dimension and scans the row-major cells.
Every entry tests the job's two endpoint indices against the column index divided by two.
-/

namespace Permanents

open Complexity Encodings LinearProgramming

/-- The total row-major matrix writer from natural interval endpoint readers. -/
def allocationMatrixCode (sites : ℕ) (left right : ℕ → ℕ) : List Bool :=
  packMatrixBits (2 * sites) ((List.range ((2 * sites) * (2 * sites))).map fun cell =>
    decide (left (cell / (2 * sites)) ≤ (cell % (2 * sites)) / 2 ∧
      (cell % (2 * sites)) / 2 ≤ right (cell / (2 * sites))))

/-- On the finite job domain the writer emits precisely the doubled-column interval matrix. -/
theorem allocationMatrixCode_eq {m : ℕ} (a : AllocationIntervals m) (left right : ℕ → ℕ)
    (hleft : ∀ job : Fin (2 * m), left job.val = (a.left job).val)
    (hright : ∀ job : Fin (2 * m), right job.val = (a.right job).val) :
    allocationMatrixCode m left right = matrixCode a.matrix := by
  unfold allocationMatrixCode matrixCode
  apply congrArg (packMatrixBits _)
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_ofFn]
  · intro cell _ hcell
    have hc : cell < (2 * m) * (2 * m) := by
      simpa only [List.length_ofFn] using hcell
    let ij := finProdFinEquiv.symm (⟨cell, hc⟩ : Fin ((2 * m) * (2 * m)))
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
      AllocationIntervals.matrix_apply]
    change decide (left ij.1.val ≤ ij.2.val / 2 ∧ ij.2.val / 2 ≤ right ij.1.val) = _
    rw [hleft ij.1, hright ij.1]

/-- Polynomial-time unary endpoint readers give a uniform polynomial-time matrix writer. -/
theorem allocationMatrixCode_mem_FP {M : List Bool → ℕ} {L R : List Bool → ℕ → ℕ}
    (hM : UnaryFn M)
    (hL : UnaryFn (fun wire => L (pairFst wire) (pairSnd wire).length))
    (hR : UnaryFn (fun wire => R (pairFst wire) (pairSnd wire).length)) :
    (fun z => allocationMatrixCode (M z) (L z) (R z)) ∈ FP := by
  let N : List Bool → ℕ := fun z => 2 * M z
  have hN : UnaryFn N := (UnaryFn.const 2).mul hM
  have hN' := hN.comp pairFst_mem_FP
  have hrow := UnaryFn.idx.div hN'
  have hsite := (UnaryFn.idx.mod hN').div (UnaryFn.const 2)
  have hleft := (hL.comp (mem_FP_pair pairFst_mem_FP hrow.mem_FP)).of_eq
    (g := fun wire => L (pairFst wire) ((pairSnd wire).length / N (pairFst wire))) (by
      intro wire
      simp only [pairFst_pair, pairSnd_pair, List.length_replicate])
  have hright := (hR.comp (mem_FP_pair pairFst_mem_FP hrow.mem_FP)).of_eq
    (g := fun wire => R (pairFst wire) ((pairSnd wire).length / N (pairFst wire))) (by
      intro wire
      simp only [pairFst_pair, pairSnd_pair, List.length_replicate])
  have hreader := ((FPPred.le hleft hsite).and (FPPred.le hsite hright)).flag_mem_FP
  have hbits := bitwise_mem_FP (len := fun z => N z * N z)
    (b := fun z cell => decide (L z (cell / N z) ≤ (cell % N z) / 2 ∧
      (cell % N z) / 2 ≤ R z (cell / N z))) (hN.mul hN) hreader (by
      intro z cell
      simp only [pairFst_pair, pairSnd_pair, List.length_replicate])
  exact packMatrixBits_mem_FP hN hbits

end Permanents
