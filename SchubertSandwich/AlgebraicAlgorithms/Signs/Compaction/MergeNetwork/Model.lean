import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.MergeNetwork.Core
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.MergeNetwork.Pair

/-! # Every level computes the composition of its verified local pair routines -/

namespace RelativizedClasses

/-- Local widths and depths agree within a level, and both register layouts are exact. -/
structure SignMergeNetworkShape (levels aux : ℕ) (frame : ℕ → ℕ) (pair : ℕ → ℕ → LayerSchedule)
    : Prop where
  width : ∀ r, r < levels → ∀ j : Fin (2 ^ (levels - (r + 1))), (pair r j.val).width =
    (pair r 0).width
  depth : ∀ r, r < levels → ∀ j : Fin (2 ^ (levels - (r + 1))), (pair r j.val).depth =
    (pair r 0).depth
  literalCount : ∀ r, r < levels → ∀ j : Fin (2 ^ (levels - (r + 1))),
    (pair r j.val).literalCount = 2 * frame r + aux
  resultCount : ∀ r, r < levels → ∀ j : Fin (2 ^ (levels - (r + 1))),
    frame (r + 1) = (pair r j.val).resultCount

/-- Read the original seed at the same literal index for every level of the network. -/
def signMergeNetworkInputs (levels aux : ℕ) (frame : ℕ → ℕ) (pair : ℕ → ℕ → LayerSchedule) (r : ℕ)
    (seed : Fin (2 ^ levels * frame 0 + aux) → Bool)
    (i : Fin (signMergeNetwork levels aux frame pair r).literalCount) : Bool :=
  seed (i.cast (signMergeNetwork_literalCount levels aux frame pair r))

end RelativizedClasses
