import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.Layout.EmitCircuitDimensions
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.RegisterPhasePlacement
import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.Arithmetic.RegisterPhases

/-! # Shifting the fixed digit patterns for the circuit dimensions -/

namespace RelativizedClasses

open Complexity Complexity.TM

private abbrev addLiteralShift := registerTriple (0 : Fin 12) 2 6 (by decide) (by decide)
    (by decide)
private abbrev addResultShift := registerTriple (0 : Fin 12) 3 7 (by decide) (by decide) (by decide)
private abbrev addWidthShift := registerTriple (1 : Fin 12) 4 8 (by decide) (by decide) (by decide)

private def shiftedDimensionSlots : Fin 7 ↪ Fin 12 where
  toFun i := if i = 0 then 6 else if i = 1 then 7 else if i = 2 then 5 else
    if i = 3 then 8 else if i = 4 then 9 else if i = 5 then 10 else 11
  inj' := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all

end RelativizedClasses
