import SchubertSandwich.Permanents.MatrixCNFCode
import SchubertSandwich.Permanents.AllocationMatrixFP
import SchubertSandwich.Permanents.OrientationCode
import SchubertSandwich.Permanents.OrientationAllocationRead

/-! # A single interval-matrix query from a Boolean matrix

The matrix formula supplies the variable bound N. Precision N+1 determines
its normalized orientation wire, whose inclusive interval endpoints write
the doubled-place allocation matrix.
-/

namespace Permanents

open Complexity Encodings

/-- Keep one more residue bit than the number of variables in the matrix formula. -/
def permanentAllocationDigits (code : List Bool) : ℕ :=
  (pairFst (matrixCNFCode code)).length + 1

/-- Normalize the matrix formula with its unary residue precision. -/
def permanentAllocationWire (code : List Bool) : List Bool :=
  satOrientationWire
    (pair (matrixCNFCode code) (List.replicate (permanentAllocationDigits code) true))

/-- Write the interval matrix read from the normalized allocation fields. -/
def permanentAllocationQuery (code : List Bool) : List Bool :=
  allocationMatrixCode (allocationWireSites (permanentAllocationWire code))
    (allocationWireJobLeft (permanentAllocationWire code))
    (allocationWireJobRight (permanentAllocationWire code))

/-- The matrix formula's unary variable bound and its extra residue bit are polynomial-time. -/
theorem permanentAllocationDigits_unary : UnaryFn permanentAllocationDigits :=
  (UnaryFn.length (mem_FP_comp matrixCNFCode_mem_FP pairFst_mem_FP)).add (UnaryFn.const 1)

attribute [local irreducible] permanentAllocationDigits

/-- The normalized graph input for the matrix formula is polynomial-time. -/
theorem permanentAllocationWire_mem_FP : permanentAllocationWire ∈ FP := by
  unfold permanentAllocationWire
  exact mem_FP_comp
    (f := fun code => pair (matrixCNFCode code)
      (List.replicate (permanentAllocationDigits code) true)) (g := satOrientationWire)
    (mem_FP_pair matrixCNFCode_mem_FP
      (permanentAllocationDigits_unary.replicate_mem_FP true)) satOrientationWire_mem_FP

attribute [local irreducible] permanentAllocationWire

/-- The allocation matrix query is written in polynomial time. -/
theorem permanentAllocationQuery_mem_FP : permanentAllocationQuery ∈ FP := by
  have hZ : (fun z => permanentAllocationWire (pairFst z)) ∈ FP :=
    mem_FP_comp (f := pairFst) (g := permanentAllocationWire)
      pairFst_mem_FP permanentAllocationWire_mem_FP
  unfold permanentAllocationQuery
  exact allocationMatrixCode_mem_FP (allocationWireSites_unary permanentAllocationWire_mem_FP)
    (allocationWireJobLeft_unary (Z := fun z => permanentAllocationWire (pairFst z))
      (I := fun z => (pairSnd z).length) hZ UnaryFn.index)
    (allocationWireJobRight_unary (Z := fun z => permanentAllocationWire (pairFst z))
      (I := fun z => (pairSnd z).length) hZ UnaryFn.index)

attribute [local irreducible] permanentAllocationQuery

/-- A formula readback identifies the residue precision with N+1. -/
theorem permanentAllocationDigits_code (code : List Bool) (n : ℕ) (f : Complexity.SAT.CNF)
    (hcode : matrixCNFCode code = boundedCNFCode n f) :
    permanentAllocationDigits code = n + 1 := by
  simp only [permanentAllocationDigits, hcode, boundedCNFCode,
    pairFst_pair, List.length_replicate]

/-- A formula readback identifies the graph input with the SAT allocation input. -/
theorem permanentAllocationWire_code (code : List Bool) (n : ℕ) (f : Complexity.SAT.CNF)
    (hcode : matrixCNFCode code = boundedCNFCode n f) :
    permanentAllocationWire code =
      satOrientationWire (pair (boundedCNFCode n f) (List.replicate (n + 1) true)) := by
  unfold permanentAllocationWire
  rw [hcode, permanentAllocationDigits_code code n f hcode]

/-- Correct interval reads make the query the canonical code of the allocation matrix. -/
theorem permanentAllocationQuery_eq (code : List Bool)
    (a : AllocationIntervals (allocationWireSites (permanentAllocationWire code)))
    (hread : ∀ job,
      (allocationWireJobLeft (permanentAllocationWire code) job.val,
        allocationWireJobRight (permanentAllocationWire code) job.val) =
          ((a.left job).val, (a.right job).val)) :
    permanentAllocationQuery code = matrixCode a.matrix := by
  unfold permanentAllocationQuery
  exact allocationMatrixCode_eq a _ _ (fun job => congrArg Prod.fst (hread job))
    (fun job => congrArg Prod.snd (hread job))

end Permanents
