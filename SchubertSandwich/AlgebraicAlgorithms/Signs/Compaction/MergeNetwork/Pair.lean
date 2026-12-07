import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.Construction.TableCompression
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.SignTensor.Payload

/-! # One fixed-capacity merge with a given moment schedule -/

namespace RelativizedClasses

/-- Each stored pattern or query row begins with its activity bit. -/
structure SignMergePairLayout where
  /-- Exponent of the word bit width. -/
  q : ℕ
  /-- Available slots in each already compressed child table. -/
  slots : ℕ
  /-- Payload bits per child pattern, excluding the activity bit. -/
  patternBits : ℕ
  /-- Payload bits per child query, excluding the activity bit. -/
  queryBits : ℕ
  /-- Common coefficient and address input bits given to the moment computation. -/
  auxBits : ℕ

namespace SignMergePairLayout

/-- Reserve one activity bit and the pattern payload for each slot of a child pattern table. -/
abbrev patternWidth (L : SignMergePairLayout) := L.slots * (L.patternBits + 1)
/-- Reserve one activity bit and the query payload for each slot of a child query table. -/
abbrev queryWidth (L : SignMergePairLayout) := L.slots * (L.queryBits + 1)
/-- A child packet stores its full pattern table followed by its full query table. -/
abbrev childWidth (L : SignMergePairLayout) := L.patternWidth + L.queryWidth
/-- A parent pattern row holds one activity bit and both child pattern payloads. -/
abbrev parentPatternBits (L : SignMergePairLayout) := L.patternBits + L.patternBits + 1
/-- A parent query row holds one activity bit and both child query payloads. -/
abbrev parentQueryBits (L : SignMergePairLayout) := L.queryBits + L.queryBits + 1
/-- A parent packet keeps the fixed slot capacity for both merged tables. -/
abbrev parentWidth (L : SignMergePairLayout) := L.slots * L.parentPatternBits + L.slots *
    L.parentQueryBits
/-- Reserve the matrix-and-moment input required by the Cramer flag circuit. -/
abbrev momentWidth (L : SignMergePairLayout) := (signCramerSource L.q).literalCount
/-- The pair starts with two contiguous child packets followed by their shared auxiliary
registers. -/
abbrev seed (L : SignMergePairLayout) := bitSource (2 * L.childWidth + L.auxBits)
/-- Enumerate candidate parent pattern payloads from the two child tables in row-major pair
order. -/
abbrev patternTensor (L : SignMergePairLayout) :=
  signTensorPayload L.slots L.slots L.patternBits L.patternBits
/-- Enumerate candidate parent query payloads from the two child tables in the same pair order. -/
abbrev queryTensor (L : SignMergePairLayout) :=
  signTensorPayload L.slots L.slots L.queryBits L.queryBits
/-- Select the occupied pattern columns and rank-increasing query rows from the tensor square. -/
abbrev compression (L : SignMergePairLayout) :=
  signTableCompression L.q (L.slots * L.slots) L.parentPatternBits L.parentQueryBits

end SignMergePairLayout

/-- Read the two slices of an interleaved pair from a common side frame. -/
def signMergePairSlices (base stride slice wire : ℕ) : AddressedGate :=
  if wire < slice then .copy (base + wire)
  else .copy (base + stride + (wire - slice))

/-- Keep both child tables while computing the matrix and exact moments. -/
abbrev signMergePairMomentFrame (L : SignMergePairLayout) (M : LayerSchedule) (route : ℕ →
    AddressedGate) :
    LayerSchedule :=
  L.seed.routeInto (M.carryAlong (2 * L.childWidth)) (M.carryRoute route AddressedGate.copy)

/-- Carry the matrix-and-moment prefix and then both child tables into the pattern stage. -/
def signMergePairMomentHold (L : SignMergePairLayout) (M : LayerSchedule) (wire : ℕ)
    : AddressedGate :=
  if wire < L.momentWidth then .copy wire else .copy (M.width + (wire - L.momentWidth))

/-- The first tensor bank reads just the child pattern slices. -/
abbrev signMergePairPatternFrame (L : SignMergePairLayout) (M : LayerSchedule) (route : ℕ →
    AddressedGate) :
    LayerSchedule :=
  (signMergePairMomentFrame L M route).routeInto (L.patternTensor.carryAlong (L.momentWidth + 2
    * L.childWidth))
    (L.patternTensor.carryRoute (signMergePairSlices M.width L.childWidth L.patternWidth)
      (signMergePairMomentHold L M))

/-- Carry the matrix-and-moment prefix and then the candidate pattern rows into the query stage. -/
def signMergePairPatternHold (L : SignMergePairLayout) (wire : ℕ) : AddressedGate :=
  if wire < L.momentWidth then .copy (L.patternTensor.width + wire)
  else .copy (wire - L.momentWidth)

/-- The query tensor reads the same child slots, with the pattern rows and moments carried beside
it. -/
abbrev signMergePairQueryFrame (L : SignMergePairLayout) (M : LayerSchedule) (route : ℕ →
    AddressedGate) :
    LayerSchedule :=
  (signMergePairPatternFrame L M route).routeInto
    (L.queryTensor.carryAlong (L.momentWidth + L.patternTensor.resultCount))
    (L.queryTensor.carryRoute
      (signMergePairSlices (L.patternTensor.width + L.momentWidth + L.patternWidth) L.childWidth
        L.queryWidth)
      (signMergePairPatternHold L))

/-- The two prepared candidate arrays are padded to the common physical word frame. -/
def signMergePairCompressionRoute (L : SignMergePairLayout) (wire : ℕ) : AddressedGate :=
  let W := L.momentWidth
  let mid := W + 2 ^ L.q * L.parentPatternBits
  if wire < W then .copy (L.queryTensor.width + wire)
  else if wire < mid then
    if wire - W < L.patternTensor.resultCount then .copy (L.queryTensor.width + W + (wire - W))
    else .constant false
  else if wire - mid < L.queryTensor.resultCount then .copy (wire - mid)
  else .constant false

/-- Run stable compression on the moments and both padded candidate arrays. -/
abbrev signMergePairCompressed (L : SignMergePairLayout) (M : LayerSchedule) (route : ℕ →
    AddressedGate) :
    LayerSchedule :=
  (signMergePairQueryFrame L M route).routeInto L.compression (signMergePairCompressionRoute L)

/-- Keep the fixed number of possible live rows from each of the two dense output banks. -/
def signMergePairCollect (L : SignMergePairLayout) (wire : ℕ) : AddressedGate :=
  let W := L.slots * L.parentPatternBits
  if wire < W then .copy wire
  else .copy (2 ^ L.q * L.parentPatternBits + (wire - W))

/-- Merge two child tables by preparing the moments and tensor rows, then gathering the retained
rows into a fixed-capacity parent packet. -/
def signMergePairSchedule (L : SignMergePairLayout) (M : LayerSchedule) (route : ℕ →
    AddressedGate) :
    LayerSchedule :=
  (signMergePairCompressed L M route).routeInto (bitSource L.parentWidth) (signMergePairCollect L)

/-- The pair reads exactly the two child packets and the shared auxiliary registers. -/
theorem signMergePairSchedule_literalCount (L : SignMergePairLayout) (M : LayerSchedule)
    (route : ℕ → AddressedGate) :
    (signMergePairSchedule L M route).literalCount = 2 * L.childWidth + L.auxBits := rfl

/-- The pair returns one complete parent packet at the declared capacity. -/
theorem signMergePairSchedule_resultCount (L : SignMergePairLayout) (M : LayerSchedule)
    (route : ℕ → AddressedGate) :
    (signMergePairSchedule L M route).resultCount = L.parentWidth := rfl

/-- One merge uses the moment depth, the compression depth and seven routing layers. -/
theorem signMergePairSchedule_depth (L : SignMergePairLayout) (M : LayerSchedule) (route : ℕ →
    AddressedGate) :
    (signMergePairSchedule L M route).depth = M.depth + L.compression.depth + 7 := by
  change 0 + (1 + M.depth) + (1 + (0 + (1 + 0))) + (1 + (0 + (1 + 0))) +
    (1 + L.compression.depth) + (1 + 0) = _
  omega

/-- The register width fits the seed, each circuit with its carried registers, the compression and
the final parent packet. -/
theorem signMergePairSchedule_width (L : SignMergePairLayout) (M : LayerSchedule) (route : ℕ →
    AddressedGate) :
    (signMergePairSchedule L M route).width =
      max (max (max (max (max L.seed.width (M.width + 2 * L.childWidth))
        (L.patternTensor.width + (L.momentWidth + 2 * L.childWidth)))
        (L.queryTensor.width + (L.momentWidth + L.patternTensor.resultCount)))
        L.compression.width) L.parentWidth := rfl

end RelativizedClasses
