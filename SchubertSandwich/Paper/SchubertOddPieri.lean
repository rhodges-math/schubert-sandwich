import SchubertSandwich.Paper.SchubertGapP

/-! # Odd coefficients on single-cycle Pieri inputs -/

namespace Sandwich

open Complexity RelativizedClasses

/-- A single-cycle Pieri input with odd Schubert coefficient. -/
def schubertOddPieri : Language := {code | SingleCyclePieriCode code} ∩ schubertOdd

/-- The restricted odd coefficient language is in parity counting. -/
theorem schubertOddPieri_mem_ParityP : schubertOddPieri ∈ ParityP :=
  ParityP_inter_P schubertOdd_mem_ParityP singleCyclePieriCode_mem_P

end Sandwich
