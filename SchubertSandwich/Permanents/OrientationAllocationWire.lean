import SchubertSandwich.Permanents.OrientationBalanceWire

/-! # Addresses for an interval allocation built from a balanced graph -/

namespace Permanents

open scoped BigOperators

/-- The indexed reads needed by the allocation writer on a balanced bipartite graph. -/
structure AllocationWireFields where
  /-- The number of capacity-one sites and the number of capacity-two sites in each block. -/
  segments : ℕ
  /-- The number of vertices. -/
  vertices : ℕ
  /-- The number of edges. -/
  edges : ℕ
  /-- The first endpoint of each edge in the vertex order. -/
  first : ℕ → ℕ
  /-- The last endpoint of each edge in the vertex order. -/
  last : ℕ → ℕ
  /-- The target indegree of each vertex. -/
  target : ℕ → ℕ

namespace AllocationWireFields

/-- Each vertex has s capacity-one sites followed by s capacity-two sites. -/
def blockWidth (fields : AllocationWireFields) : ℕ := 2 * fields.segments

/-- Count all sites in the consecutive vertex blocks. -/
def sites (fields : AllocationWireFields) : ℕ := fields.vertices * fields.blockWidth

/-- Read the initial capacity of a site from its position within a block. -/
def capacity (fields : AllocationWireFields) (site : ℕ) : ℕ :=
  if site % fields.blockWidth < fields.segments then 1 else 2

/-- The last site of a block has fewer prefix jobs by that vertex's target. -/
def multiplicity (fields : AllocationWireFields) (site : ℕ) : ℕ :=
  if site % fields.blockWidth + 1 = fields.blockWidth then
    2 - fields.target (site / fields.blockWidth)
  else fields.capacity site

/-- Count prefix jobs belonging to sites before the given site. -/
def prefixOffset (fields : AllocationWireFields) (site : ℕ) : ℕ :=
  ∑ earlier ∈ Finset.range site, fields.multiplicity earlier

/-- Count all prefix jobs across all sites. -/
def prefixCount (fields : AllocationWireFields) : ℕ := fields.prefixOffset fields.sites

/-- Locate the deadline of a prefix job in site order. -/
def prefixSite (fields : AllocationWireFields) (job : ℕ) : ℕ :=
  ∑ site ∈ Finset.range fields.sites,
    if fields.prefixOffset site ≤ job ∧ job < fields.prefixOffset (site + 1) then site else 0

/-- Enumerate the capacity-one sites in increasing order for the forced jobs. -/
def forcedSite (fields : AllocationWireFields) (job : ℕ) : ℕ :=
  job / fields.segments * fields.blockWidth + job % fields.segments

/-- Read the inclusive first allowed site of an edge, prefix or forced job. -/
def jobLeft (fields : AllocationWireFields) (job : ℕ) : ℕ :=
  let prefixEnd := fields.edges + fields.prefixCount
  if job < fields.edges then (fields.first job + 1) * fields.blockWidth
  else if job < prefixEnd then 0 else fields.forcedSite (job - prefixEnd)

/-- Read the inclusive last allowed site of an edge, prefix or forced job. -/
def jobRight (fields : AllocationWireFields) (job : ℕ) : ℕ :=
  let prefixEnd := fields.edges + fields.prefixCount
  if job < fields.edges then (fields.last job + 1) * fields.blockWidth - 1
  else if job < prefixEnd then fields.prefixSite (job - fields.edges)
  else fields.forcedSite (job - prefixEnd)

end AllocationWireFields

/-- Read the balanced graph fields directly from the normalized formula and precision. -/
def orientationAllocationFields (wire : List Bool) : AllocationWireFields where
  segments := orientationWireSegments wire
  vertices := balancedWireVertices wire
  edges := balancedWireEdges wire
  first := balancedWireLeftEndpoint wire
  last := balancedWireRightEndpoint wire
  target := balancedWireTarget wire

/-- The number of sites across all blocks. -/
def allocationWireSites (wire : List Bool) := (orientationAllocationFields wire).sites

/-- The first allowed site of a specified job. -/
def allocationWireJobLeft (wire : List Bool) := (orientationAllocationFields wire).jobLeft

/-- The last allowed site of a specified job. -/
def allocationWireJobRight (wire : List Bool) := (orientationAllocationFields wire).jobRight

end Permanents
