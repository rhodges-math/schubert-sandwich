import SchubertSandwich.Permanents.IntervalEncoding
import SchubertSandwich.Permanents.PermanentMembership
import SchubertSandwich.RelativizedClasses.ParityCounts

/-! # Counting interval matrix matchings

An interval-domain test is polynomial time. Passing valid interval codes to
the permanent and replacing other codes by a malformed string therefore
realizes the interval permanent as an ordinary polynomial witness count.
-/

noncomputable section

namespace Permanents

open Complexity Encodings RelativizedClasses
open scoped Classical

/-- The permanent restricted to positive interval matrix codes is a SharpP function. -/
theorem intervalPerm01_mem_SharpP : intervalPerm01 ∈ SharpP := by
  let guard := fun code : List Bool => if IntervalMatrixCode code then code else []
  have hguard : guard ∈ FP := FPPred.ite_mem_FP intervalMatrixCode_fpPred id_mem_FP
    (constFn_mem_FP [])
  have hcount := SharpP_preimage perm01_mem_SharpP hguard
  have hnil : ¬MatrixCodeValid ([] : List Bool) := by
    intro h
    change 0 = matrixOrder [] + 1 + matrixOrder [] * matrixOrder [] at h
    omega
  have heq : (fun code => perm01 (guard code)) = intervalPerm01 := by
    funext code
    by_cases h : IntervalMatrixCode code
    · simp only [guard, h, ite_true, intervalPerm01]
    · simp only [guard, h, ite_false, intervalPerm01, perm01_of_invalid hnil]
  rwa [heq] at hcount

end Permanents
