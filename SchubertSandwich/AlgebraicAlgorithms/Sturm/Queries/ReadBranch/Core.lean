import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.SpecializedReadProjectionFactors
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Readout.SpecializedReadProjRank
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Readout.ReadPivotMetadata
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.SpecializedReadPrefixBank

/-! # Carry the guards and local sign registers through the specialized query -/

namespace RelativizedClasses

/-- Run a circuit on the current frame and retain the designated side addresses. -/
abbrev sturmCarryFrame (S W : LayerSchedule) (side : ℕ) (keep : ℕ → AddressedGate)
    : LayerSchedule :=
  S.routeInto (W.carryAlong side) (W.carryRoute AddressedGate.copy keep)

/-- A carried Sturm frame evaluates the circuit on source registers and keeps the outputs of the
specified side routes. -/
theorem sturmCarryFrame_contents (S W : LayerSchedule) (side : ℕ) (keep : ℕ → AddressedGate)
    (input : Fin S.literalCount → Bool) :
    let T := sturmCarryFrame S W side keep
    let read := S.contents input S.depth
    let args := fun i : Fin W.literalCount => read i.val
    let saved := fun i : Fin side => (keep i.val).eval read
    T.contents input T.depth = (W.carryAlong side).contents (W.carryInputs args saved) W.depth :=
  LayerSchedule.routeCarryAlong_contents S W side AddressedGate.copy keep input

/-- A core output of the carried frame equals the circuit circuit evaluated on the source's terminal
registers. -/
theorem sturmCarryFrame_read (S W : LayerSchedule) (side : ℕ) (keep : ℕ → AddressedGate)
    (input : Fin S.literalCount → Bool) (i : Fin W.resultCount) :
    let T := sturmCarryFrame S W side keep
    T.contents input T.depth i.val = W.circuit.eval (fun j => S.contents input S.depth
      j.val) i := by
  intro T
  rw [sturmCarryFrame_contents]
  refine (W.carryAlong_core _ _ (i.isLt.trans_le W.resultCount_le)).trans ?_
  exact (W.eval_eq_contents _ i).symm

/-- A retained register after the circuit workspace is the specified gate evaluated on the source's
terminal registers. -/
theorem sturmCarryFrame_retained (S W : LayerSchedule) (side : ℕ) (keep : ℕ → AddressedGate)
    (input : Fin S.literalCount → Bool) (i : Fin side) :
    let T := sturmCarryFrame S W side keep
    T.contents input T.depth (W.width + i.val) = (keep i.val).eval (S.contents input S.depth) := by
  intro T
  rw [sturmCarryFrame_contents]
  exact W.carryAlong_retained _ _ le_rfl i

/-- An identity frame on the source width reads the source's terminal registers exactly. -/
theorem sturmCopySource_contents (S : LayerSchedule) (input : Fin S.literalCount → Bool) :
    (bitSource S.width).contents (fun i => S.contents input S.depth i.val) 0 = S.contents
      input S.depth := by
  funext i
  by_cases hi : i < S.width
  · exact bitSource_contents _ ⟨i, hi⟩
  · exact (contents_zero_outside (bitSource S.width) _ 0 i hi).trans
      (contents_zero_outside S input S.depth i hi).symm

/-- All coordinate and polynomial-address data for one degree branch. -/
structure SturmProjectionBranch where
  /-- The address length for a degree slot. -/
  q : ℕ
  /-- The base address of the projected sign record. -/
  base : ℕ
  /-- The degree of the first Sturm polynomial. -/
  leftDegree : ℕ
  /-- The degree of the second Sturm polynomial. -/
  rightDegree : ℕ
  /-- The sign columns used by the selected degree branch. -/
  columns : SturmEndpointColumns

namespace SturmProjectionBranch

/-- The branch has one degree slot for each address of length `q`. -/
abbrev capacity (B : SturmProjectionBranch) := 2 ^ B.q
/-- Reserve two sign bits for each address triple of length `q` per coordinate. -/
abbrev localWidth (B : SturmProjectionBranch) := 2 ^ (B.q + B.q + B.q) * 2

/-- Load the two projected rows and compute the flags for their proposed degrees. -/
def degreeWorker (B : SturmProjectionBranch) (S : LayerSchedule) : LayerSchedule :=
  sturmProjectionDegreeGuards (bitSource S.width) B.q B.base B.columns

/-- Run the degree guards and retain the entire source frame behind them. -/
def degreeFrame (B : SturmProjectionBranch) (S : LayerSchedule) : LayerSchedule :=
  sturmCarryFrame S (B.degreeWorker S) S.width AddressedGate.copy

/-- Address the chosen degree in the reversed degree block for the selected side. -/
def guardAddress (B : SturmProjectionBranch) (side : Bool) : ℕ :=
  (if side then (firstPassingSchedule B.q).width else 0) +
    (B.capacity - ((if side then B.rightDegree else B.leftDegree) + 1))

/-- Use the retained projection columns to compute the ranks of the nonzero pivots. -/
def pivotWorker (B : SturmProjectionBranch) (S : LayerSchedule) : LayerSchedule :=
  sturmProjectionPivotRanks (bitSource (B.degreeFrame S).width) B.q
    ((B.degreeWorker S).width + B.base) B.leftDegree B.columns

/-- Keep the local sign tests, leading signs and degree guards next to the pivot ranks. -/
def pivotRetained (B : SturmProjectionBranch) (S : LayerSchedule) (wire : ℕ) : AddressedGate :=
  let base := (B.degreeWorker S).width + B.base
  if wire < B.localWidth then sturmProjectionLocalRoute B.q base B.columns wire
  else if wire < B.localWidth + 4 then sturmProjectionLeadingRoute base B.columns (wire -
    B.localWidth)
  else .copy (B.guardAddress (decide (wire = B.localWidth + 5)))

/-- Combine the pivot ranks with the retained signs and branch guards. -/
def pivotFrame (B : SturmProjectionBranch) (S : LayerSchedule) : LayerSchedule :=
  sturmCarryFrame (B.degreeFrame S) (B.pivotWorker S) (B.localWidth + 6) (B.pivotRetained S)

/-- Gather the local factors using the pivot ranks and retained sign tests. -/
def factorWorker (B : SturmProjectionBranch) (S : LayerSchedule) : LayerSchedule :=
  sturmLocalGather (bitSource (B.pivotFrame S).width) B.q 0 (B.pivotWorker S).width

/-- Preserve the rank flags and the six leading-sign and guard bits during the factor
computation. -/
def factorRetained (B : SturmProjectionBranch) (S : LayerSchedule) (wire : ℕ) : AddressedGate :=
  if wire < B.capacity * B.capacity then .copy wire
  else .copy ((B.pivotWorker S).width + B.localWidth + (wire - B.capacity * B.capacity))

/-- Pack the gathered factors together with the retained rank flags and six sign and guard bits. -/
def factorFrame (B : SturmProjectionBranch) (S : LayerSchedule) : LayerSchedule :=
  sturmCarryFrame (B.pivotFrame S) (B.factorWorker S) (B.capacity * B.capacity + 6)
    (B.factorRetained S)

/-- Compute active and parity bits for the ranked pivots. -/
def metadataWorker (B : SturmProjectionBranch) (S : LayerSchedule) : LayerSchedule :=
  sturmPivotMetadata (bitSource (B.factorFrame S).width) B.q (B.factorWorker S).width

/-- Keep the local factor signs, pad unused positions with false and preserve the leading signs and
degree guards. -/
def metadataRetained (B : SturmProjectionBranch) (S : LayerSchedule) (wire : ℕ) : AddressedGate :=
  if wire < 2 * B.capacity then
    if wire / 2 + 2 < B.capacity then .copy wire else .constant false
  else .copy ((B.factorWorker S).width + B.capacity * B.capacity + (wire - 2 * B.capacity))

/-- Assemble pivot metadata, local factors, initial signs and degree guards for endpoint
variation. -/
def endpointFrame (B : SturmProjectionBranch) (S : LayerSchedule) : LayerSchedule :=
  sturmCarryFrame (B.factorFrame S) (B.metadataWorker S) (2 * B.capacity + 6) (B.metadataRetained S)

/-- Locate the initial signs, parity bits, factor signs and active flags in the endpoint frame. -/
def endpointRegisters (B : SturmProjectionBranch) (S : LayerSchedule) : SturmEndpointRegisters where
  initial i := (B.metadataWorker S).width + (2 * B.capacity + i)
  parity i := 2 * i + 1
  factors i := (B.metadataWorker S).width + i
  active i := 2 * i

/-- Locate the retained left or right degree guard in the endpoint frame. -/
def endpointGuard (B : SturmProjectionBranch) (S : LayerSchedule) (side : Bool) : ℕ :=
  (B.metadataWorker S).width + (2 * B.capacity + if side then 5 else 4)

end SturmProjectionBranch

end RelativizedClasses
