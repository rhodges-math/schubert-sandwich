import SchubertSandwich.Permanents.OrientationCode
import SchubertSandwich.Permanents.OrientationAllocationCode

/-! # Exact readback of the graph and interval records -/

namespace Permanents

open Complexity Encodings

/-- The serialized subdivision preserves all three count headers and each bounded field. -/
theorem subdividedOrientationCode_fields (wire : List Bool) :
    let code := subdividedOrientationCode wire
    let left := pairFst code
    let right := pairFst (pairSnd code)
    let targets := pairSnd (pairSnd code)
    (pairFst left).length = subdividedWireEdges wire ∧
    (pairFst right).length = subdividedWireEdges wire ∧
    (pairFst targets).length = subdividedWireVertices wire ∧
    (∀ edge < subdividedWireEdges wire,
      naturalRecordAt (subdividedWireVertices wire) left edge =
        min (subdividedWireOldEndpoint wire edge) (subdividedWireVertices wire) ∧
      naturalRecordAt (subdividedWireVertices wire) right edge =
        min (subdividedWireNewEndpoint wire edge) (subdividedWireVertices wire)) ∧
    ∀ vertex < subdividedWireVertices wire,
      naturalRecordAt 2 targets vertex = min (subdividedWireTarget wire vertex) 2 := by
  simp only [subdividedOrientationCode, pairFst_pair, pairSnd_pair, naturalRecordCode_count]
  exact ⟨trivial, trivial, trivial, fun _ hi => ⟨naturalRecordAt_code _ _ _ _ hi,
    naturalRecordAt_code _ _ _ _ hi⟩, fun _ hi => naturalRecordAt_code _ _ _ _ hi⟩

end Permanents
