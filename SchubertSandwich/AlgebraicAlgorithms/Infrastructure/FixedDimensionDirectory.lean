import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.Arithmetic.FieldBudget
import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.Layout.PrepareDimensions
import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.BorrowedFrames

/-! # A shared directory output program for shifted power-of-two dimensions -/

namespace RelativizedClasses

open Complexity Complexity.TM

private abbrev dimensionResultSlots (block : ℕ) : Fin 12 ↪ Fin (arithmeticTapeCount 12 6 block) :=
  tapeSlice 1 12 _ (by change 1 + 12 ≤ 1 + 12 + 6 * (block + 1); omega)

end RelativizedClasses
