import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.Layout.EmitRegisterCode
import Mathlib.Tactic.FinCases

/-! # Packing the four advertised circuit dimensions -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- Assign the source, second source, and destination of a three-register machine. -/
def registerTriple {n : ℕ} (left right target : Fin n) (firstTwo : left ≠ right)
    (firstLast : left ≠ target) (secondLast : right ≠ target) : Fin 3 ↪ Fin n where
  toFun i := if i = 0 then left else if i = 1 then right else target
  inj' := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all

/-- The first slot selects the first register of the triple. -/
@[simp] private theorem registerTriple_atZero {n : ℕ} {a b c : Fin n}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : registerTriple a b c ab ac bc 0 = a := rfl

/-- The second slot selects the second register of the triple. -/
@[simp] private theorem registerTriple_atOne {n : ℕ} {a b c : Fin n}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : registerTriple a b c ab ac bc 1 = b := rfl

/-- The third slot selects the third register of the triple. -/
@[simp] private theorem registerTriple_atTwo {n : ℕ} {a b c : Fin n}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : registerTriple a b c ab ac bc 2 = c := rfl

private abbrev dimensionsTail : Fin 3 ↪ Fin 7 :=
  registerTriple 2 3 4 (by decide) (by decide) (by decide)

private abbrev dimensionsMiddle : Fin 3 ↪ Fin 7 :=
  registerTriple 1 4 5 (by decide) (by decide) (by decide)

private abbrev dimensionsHead : Fin 3 ↪ Fin 7 :=
  registerTriple 0 5 6 (by decide) (by decide) (by decide)

end RelativizedClasses
