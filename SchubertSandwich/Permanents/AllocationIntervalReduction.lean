import SchubertSandwich.Permanents.SATAllocation
import SchubertSandwich.Permanents.SATAllocationMatrix
import SchubertSandwich.Permanents.SATAllocationCounting
import SchubertSandwich.RelativizedClasses.CountAnswerResidue
import SchubertSandwich.RelativizedClasses.Metric

/-! # A metric reduction from permanent to interval permanent

The interval query is the doubled-place allocation matrix for the matrix's
parsimonious SAT formula at precision N+1. Dividing by 2^m removes the site
slot labels; taking the remaining N+1 low bits gives the exact original count.
-/

noncomputable section

namespace Permanents

open Complexity Complexity.SAT Encodings RelativizedClasses
open scoped Classical

attribute [local irreducible] permanentAllocationWire permanentAllocationQuery
  permanentAllocationDigits

/-- The matrix query represents positive intervals and preserves enough count bits. -/
theorem permanentAllocationQuery_spec (code : List Bool) :
    ∃ a : AllocationIntervals (allocationWireSites (permanentAllocationWire code)),
      permanentAllocationQuery code = matrixCode a.matrix ∧
      0 < allocationWireSites (permanentAllocationWire code) ∧
      Nat.ModEq (2 ^ permanentAllocationDigits code) a.count (perm01 code) ∧
      perm01 code < 2 ^ permanentAllocationDigits code := by
  obtain ⟨n, f, hcode, hwidth, hthree, hcount⟩ := matrixCNFCode_spec code
  have hwire := permanentAllocationWire_code code n f hcode
  have hdigits := permanentAllocationDigits_code code n f hcode
  have h := satAllocation_spec n f hwidth hthree (n + 1) (by omega)
  change ∃ a : AllocationIntervals (allocationWireSites
      (satOrientationWire (pair (boundedCNFCode n f) (List.replicate (n + 1) true)))),
    _ at h
  rw [← hwire] at h
  obtain ⟨a, hread, hpos, _, hmod⟩ := h
  have hmod' : Nat.ModEq (2 ^ permanentAllocationDigits code) a.count (perm01 code) := by
    have hmod' : Nat.ModEq (2 ^ (n + 1)) a.count (perm01 code) := by
      rwa [hcount] at hmod
    exact Eq.mpr (congrArg (fun t : ℕ => Nat.ModEq (2 ^ t) a.count (perm01 code)) hdigits) hmod'
  have hsmall : countCNF n f < 2 ^ (n + 1) := by
    have hbound := countCNF_le n f
    have hpositive : 0 < 2 ^ n := pow_pos (by decide) _
    rw [pow_succ]
    omega
  rw [hcount] at hsmall
  refine ⟨a, permanentAllocationQuery_eq code a hread, hpos, hmod', ?_⟩
  exact Eq.mpr (congrArg (fun t : ℕ => perm01 code < 2 ^ t) hdigits) hsmall

/-- Every matrix query lies in the positive interval-matrix domain. -/
theorem permanentAllocationQuery_interval (code : List Bool) :
    IntervalMatrixCode (permanentAllocationQuery code) := by
  obtain ⟨a, hquery, hpositive, _, _⟩ := permanentAllocationQuery_spec code
  rw [hquery]
  refine ⟨matrixCode_valid a.matrix, ?_, ?_⟩
  · rw [matrixOrder_matrixCode]
    omega
  · rw [matrixOrder_matrixCode, matrixEntries_matrixCode]
    exact a.isIntervalMatrix

/-- One allocation-matrix query computes the unrestricted permanent exactly. -/
def permanentAllocationMetricReduction : MetricReduction perm01 intervalPerm01 where
  query := permanentAllocationQuery
  finish := shiftedResidueCountAnswer
    (fun code => allocationWireSites (permanentAllocationWire code)) permanentAllocationDigits
  query_mem_FP := permanentAllocationQuery_mem_FP
  finish_mem_FP := shiftedResidueCountAnswer_mem_FP
    (allocationWireSites_unary permanentAllocationWire_mem_FP) permanentAllocationDigits_unary
  correct code := by
    obtain ⟨a, hquery, _, hmod, hsmall⟩ := permanentAllocationQuery_spec code
    rw [shiftedResidueCountAnswer_pair,
      intervalPerm01_of_mem (permanentAllocationQuery_interval code), hquery,
      perm01_matrixCode, a.permanent_eq,
      Nat.mul_div_cancel_left _ (pow_pos (by decide) _)]
    apply congrArg binaryCountCode
    change a.count % 2 ^ permanentAllocationDigits code =
      perm01 code % 2 ^ permanentAllocationDigits code at hmod
    rwa [Nat.mod_eq_of_lt hsmall] at hmod

/-- The metric reduction makes only positive interval-matrix queries. -/
theorem permanentAllocationMetric_queryIn :
    permanentAllocationMetricReduction.QueryIn IntervalMatrixCode :=
  permanentAllocationQuery_interval

end Permanents
