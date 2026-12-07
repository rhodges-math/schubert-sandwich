import SchubertSandwich.Permanents.OrientationAllocationWire
import SchubertSandwich.Permanents.OrientationBalanceRead

/-! # Polynomial-time reads for the allocation job intervals -/

namespace Permanents.AllocationWireFields

open Complexity

/-- Polynomial-time indexed access to the field values used by the interval construction. -/
structure Readable (F : List Bool → AllocationWireFields) : Prop where
  /-- The unary precision. -/
  segments : UnaryFn (fun z => (F z).segments)
  /-- The unary vertex count. -/
  vertices : UnaryFn (fun z => (F z).vertices)
  /-- The unary edge count. -/
  edges : UnaryFn (fun z => (F z).edges)
  /-- The first endpoint addressed by an edge index. -/
  first : UnaryFn (fun z => (F (pairFst z)).first (pairSnd z).length)
  /-- The last endpoint addressed by an edge index. -/
  last : UnaryFn (fun z => (F (pairFst z)).last (pairSnd z).length)
  /-- The target addressed by a vertex index. -/
  target : UnaryFn (fun z => (F (pairFst z)).target (pairSnd z).length)

variable {F : List Bool → AllocationWireFields} {I : List Bool → ℕ}

private theorem read_at {entry : List Bool → ℕ → ℕ}
    (h : UnaryFn (fun z => entry (pairFst z) (pairSnd z).length)) (hI : UnaryFn I) :
    UnaryFn (fun z => entry z (I z)) := by
  refine (h.comp (mem_FP_pair id_mem_FP hI.mem_FP)).of_eq fun z => ?_
  simp only [pairFst_pair, pairSnd_pair, List.length_replicate, id_eq]

/-- The block width is computable in unary polynomial time. -/
theorem Readable.blockWidth (h : Readable F) : UnaryFn (fun z => (F z).blockWidth) :=
  (UnaryFn.const 2).mul h.segments

/-- The number of sites is computable in unary polynomial time. -/
theorem Readable.sites (h : Readable F) : UnaryFn (fun z => (F z).sites) :=
  h.vertices.mul h.blockWidth

/-- The original capacity of a chosen site is computable in unary polynomial time. -/
theorem Readable.capacity (h : Readable F) (hI : UnaryFn I) :
    UnaryFn (fun z => (F z).capacity (I z)) :=
  UnaryFn.ite (FPPred.lt (hI.mod h.blockWidth) h.segments) (UnaryFn.const 1) (UnaryFn.const 2)

/-- The local number of prefix jobs is computable in unary polynomial time. -/
theorem Readable.multiplicity (h : Readable F) (hI : UnaryFn I) :
    UnaryFn (fun z => (F z).multiplicity (I z)) := by
  have hlast := FPPred.eq ((hI.mod h.blockWidth).add (UnaryFn.const 1)) h.blockWidth
  have hb := read_at (entry := fun z i => (F z).target i) h.target (hI.div h.blockWidth)
  exact UnaryFn.ite hlast ((UnaryFn.const 2).sub hb) (h.capacity hI)

/-- Indexed field access is preserved by polynomial-time input transformations. -/
theorem Readable.comp {Z : List Bool → List Bool} (h : Readable F) (hZ : Z ∈ FP) :
    Readable (F ∘ Z) := by
  have hp := mem_FP_pair (mem_FP_comp pairFst_mem_FP hZ) pairSnd_mem_FP
  refine ⟨h.segments.comp hZ, h.vertices.comp hZ, h.edges.comp hZ, ?_, ?_, ?_⟩
  · exact (h.first.comp hp).of_eq fun z => by
      simp only [Function.comp_apply, pairFst_pair, pairSnd_pair]
  · exact (h.last.comp hp).of_eq fun z => by
      simp only [Function.comp_apply, pairFst_pair, pairSnd_pair]
  · exact (h.target.comp hp).of_eq fun z => by
      simp only [Function.comp_apply, pairFst_pair, pairSnd_pair]

/-- Summing the prefix multiplicities before the chosen site is polynomial time. -/
theorem Readable.prefixOffset (h : Readable F) (hI : UnaryFn I) :
    UnaryFn (fun z => (F z).prefixOffset (I z)) := by
  have hdata := (h.comp pairFst_mem_FP).multiplicity UnaryFn.index
  refine (hI.sum hdata).of_eq fun z => ?_
  simp only [AllocationWireFields.prefixOffset, Function.comp_apply, pairFst_pair, pairSnd_pair,
    List.length_replicate]

/-- The total number of prefix jobs is computable in unary polynomial time. -/
theorem Readable.prefixCount (h : Readable F) : UnaryFn (fun z => (F z).prefixCount) :=
  h.prefixOffset h.sites

/-- Scanning the prefix offsets determines the deadline in polynomial time. -/
theorem Readable.prefixSite (h : Readable F) (hI : UnaryFn I) :
    UnaryFn (fun z => (F z).prefixSite (I z)) := by
  have hdata := h.comp pairFst_mem_FP
  have hlo := hdata.prefixOffset UnaryFn.index
  have hhi := hdata.prefixOffset (UnaryFn.index.add (UnaryFn.const 1))
  have hindex := hI.comp pairFst_mem_FP
  have hselect := UnaryFn.ite ((FPPred.le hlo hindex).and (FPPred.lt hindex hhi))
    UnaryFn.index (UnaryFn.const 0)
  refine (h.sites.sum hselect).of_eq fun z => ?_
  simp only [AllocationWireFields.prefixSite, Function.comp_apply, pairFst_pair, pairSnd_pair,
    List.length_replicate]

/-- The site of a forced job is computable in unary polynomial time. -/
theorem Readable.forcedSite (h : Readable F) (hI : UnaryFn I) :
    UnaryFn (fun z => (F z).forcedSite (I z)) :=
  ((hI.div h.segments).mul h.blockWidth).add (hI.mod h.segments)

/-- The inclusive first allowed site of a job is computable in unary polynomial time. -/
theorem Readable.jobLeft (h : Readable F) (hI : UnaryFn I) :
    UnaryFn (fun z => (F z).jobLeft (I z)) := by
  have hP := h.edges.add h.prefixCount
  have hb := read_at (entry := fun z i => (F z).first i) h.first hI
  have hL := (hb.add (UnaryFn.const 1)).mul h.blockWidth
  exact UnaryFn.ite (FPPred.lt hI h.edges) hL (UnaryFn.ite (FPPred.lt hI hP) (UnaryFn.const 0)
    (h.forcedSite (hI.sub hP)))

/-- The inclusive last allowed site of a job is computable in unary polynomial time. -/
theorem Readable.jobRight (h : Readable F) (hI : UnaryFn I) :
    UnaryFn (fun z => (F z).jobRight (I z)) := by
  have hP := h.edges.add h.prefixCount
  have hb := read_at (entry := fun z i => (F z).last i) h.last hI
  have hR := (hb.add (UnaryFn.const 1)).mul h.blockWidth
  exact UnaryFn.ite (FPPred.lt hI h.edges) (hR.sub (UnaryFn.const 1))
    (UnaryFn.ite (FPPred.lt hI hP) (h.prefixSite (hI.sub h.edges)) (h.forcedSite (hI.sub hP)))

end Permanents.AllocationWireFields

namespace Permanents

open Complexity

/-- The normalized formula and precision give polynomial-time access to balanced graph fields. -/
theorem orientationAllocationFields_readable :
    AllocationWireFields.Readable orientationAllocationFields :=
  ⟨orientationWireSegments_unary id_mem_FP, balancedWireVertices_unary id_mem_FP,
    balancedWireEdges_unary id_mem_FP, balancedWireLeftEndpoint_unary pairFst_mem_FP UnaryFn.index,
    balancedWireRightEndpoint_unary pairFst_mem_FP UnaryFn.index,
    balancedWireTarget_unary pairFst_mem_FP UnaryFn.index⟩

/-- The number of allocation sites can be computed in unary polynomial time. -/
theorem allocationWireSites_unary {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    UnaryFn (fun z => allocationWireSites (Z z)) :=
  (orientationAllocationFields_readable.comp hZ).sites

/-- The first allowed site can be computed in unary polynomial time. -/
theorem allocationWireJobLeft_unary {Z : List Bool → List Bool} {I : List Bool → ℕ}
    (hZ : Z ∈ FP) (hI : UnaryFn I) : UnaryFn (fun z => allocationWireJobLeft (Z z) (I z)) :=
  (orientationAllocationFields_readable.comp hZ).jobLeft hI

/-- The last allowed site can be computed in unary polynomial time. -/
theorem allocationWireJobRight_unary {Z : List Bool → List Bool} {I : List Bool → ℕ}
    (hZ : Z ∈ FP) (hI : UnaryFn I) : UnaryFn (fun z => allocationWireJobRight (Z z) (I z)) :=
  (orientationAllocationFields_readable.comp hZ).jobRight hI

end Permanents
