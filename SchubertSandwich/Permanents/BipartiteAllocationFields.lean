import SchubertSandwich.Permanents.OrientationAllocationCode

/-! # Polynomial-time interval records for bipartite allocation graphs -/

namespace Permanents

open Complexity Encodings
open scoped BigOperators

/-- The optional forced edge makes the first part's target sum even. -/
def allocationParityPad (leftCount : ℕ) (leftTarget : ℕ → ℕ) : ℕ :=
  (∑ i ∈ Finset.range leftCount, leftTarget i) % 2

/-- Order the vertex parts and add one forced edge exactly when the first sum is odd. -/
def bipartiteAllocationFields (s l r e : ℕ) (left right bLeft bRight : ℕ → ℕ) :
    AllocationWireFields :=
  let p := allocationParityPad l bLeft
  { segments := s
    vertices := l + r + 2 * p
    edges := e + p
    first := fun i => if i < e then left i else l + (i - e)
    last := fun i => l + p + (if i < e then right i else r + (i - e))
    target := fun i =>
      if i < l then bLeft i else if i < l + p then 1
      else if i < l + p + r then bRight (i - (l + p)) else 0 }

/-- Polynomial-time graph readers give polynomial-time access to the normalized fields. -/
theorem bipartiteAllocationFields_readable
    {S L R E : List Bool → ℕ} {A B U V : List Bool → ℕ → ℕ}
    (hS : UnaryFn S) (hL : UnaryFn L) (hR : UnaryFn R) (hE : UnaryFn E)
    (hA : UnaryFn fun z => A (pairFst z) (pairSnd z).length)
    (hB : UnaryFn fun z => B (pairFst z) (pairSnd z).length)
    (hU : UnaryFn fun z => U (pairFst z) (pairSnd z).length)
    (hV : UnaryFn fun z => V (pairFst z) (pairSnd z).length) :
    AllocationWireFields.Readable
      (fun z => bipartiteAllocationFields (S z) (L z) (R z) (E z) (A z) (B z) (U z) (V z)) := by
  have hP : UnaryFn (fun z => allocationParityPad (L z) (U z)) := by
    refine ((hL.sum hU).mod (UnaryFn.const 2)).of_eq fun z => ?_
    simp only [allocationParityPad, pairFst_pair, pairSnd_pair, List.length_replicate]
  have hL' := hL.comp pairFst_mem_FP
  have hR' := hR.comp pairFst_mem_FP
  have hE' := hE.comp pairFst_mem_FP
  have hP' := hP.comp pairFst_mem_FP
  have hpart := hL'.add hP'
  have hiz := UnaryFn.index.sub hpart
  have hv : UnaryFn (fun z => V (pairFst z) ((pairSnd z).length -
      (L (pairFst z) + allocationParityPad (L (pairFst z)) (U (pairFst z))))) := by
    refine (hV.comp (mem_FP_pair pairFst_mem_FP hiz.mem_FP)).of_eq fun z => ?_
    simp only [pairFst_pair, pairSnd_pair, List.length_replicate]
  have hOldEdge := FPPred.lt UnaryFn.index hE'
  exact ⟨hS, (hL.add hR).add ((UnaryFn.const 2).mul hP), hE.add hP,
    UnaryFn.ite hOldEdge hA (hL'.add (UnaryFn.index.sub hE')),
    hpart.add (UnaryFn.ite hOldEdge hB (hR'.add (UnaryFn.index.sub hE'))),
    UnaryFn.ite (FPPred.lt UnaryFn.index hL') hU
      (UnaryFn.ite (FPPred.lt UnaryFn.index hpart) (UnaryFn.const 1)
        (UnaryFn.ite (FPPred.lt UnaryFn.index (hpart.add hR')) hv (UnaryFn.const 0)))⟩

/-- Write the capacity-one and capacity-two sites and only the original jobs. -/
def AllocationWireFields.mixedCode (fields : AllocationWireFields) : List Bool :=
  let jobs := fields.edges + fields.prefixCount
  pair (naturalRecordCode fields.sites fields.capacity)
    (pair (naturalRecordCode jobs fields.jobLeft) (naturalRecordCode jobs fields.jobRight))

/-- The first allocation record is polynomial-time before adding the singleton jobs. -/
theorem AllocationWireFields.Readable.mixedCode_mem_FP {F : List Bool → AllocationWireFields}
    (h : AllocationWireFields.Readable F) : (fun z => (F z).mixedCode) ∈ FP := by
  have hi := h.comp pairFst_mem_FP
  have hcount := h.edges.add h.prefixCount
  exact mem_FP_pair (naturalRecordCode_mem_FP h.sites (hi.capacity UnaryFn.index))
    (mem_FP_pair (naturalRecordCode_mem_FP hcount (hi.jobLeft UnaryFn.index))
      (naturalRecordCode_mem_FP hcount (hi.jobRight UnaryFn.index)))

end Permanents
