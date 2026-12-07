import SchubertSandwich.Paper.Parameters
import SchubertSandwich.LinearProgramming.Matrix.InverseInnerFP
import SchubertSandwich.LinearProgramming.Matrix.InverseOuterFP
import SchubertSandwich.LinearProgramming.Matrix.RowReductionNormal
import SchubertSandwich.LinearProgramming.Matrix.SlabBoxFP

/-! # Cleared comparisons for the two cube predicates -/

namespace Sandwich

open LinearProgramming

/-- The retained marker is at most one at the common predicate denominator. -/
def integerCubeRetained (n s : ℕ) (M : ℤ) : Prop :=
  M ≤ (predicateDenominator n s : ℤ)

/-- Test the conditioning margin at the common denominator. -/
def integerCubeGood (n s : ℕ) (B : ℕ → ℕ → ℤ) : Prop :=
  inverseGoodTest B (coordinateDimension n) (predicateDenominator n s)
    (predicateGoodNum n s) (predicateDenominator n s)

/-- Use the inverse-coordinate outer box on good cubes and the slab on the other cubes. -/
def integerCubeOuter (n s : ℕ) (B : ℕ → ℕ → ℤ) (X : ℕ → ℤ) : Prop :=
  let d := coordinateDimension n
  let D := (predicateDenominator n s : ℤ)
  let R := (predicateRadiusNum n s : ℤ)
  let E := (predicateErrorNum n s : ℤ)
  (integerCubeGood n s B ∧ inverseOuterTest B d D R E X) ∨
    (¬integerCubeGood n s B ∧
      slabBoxTest d D (coverBound n + 1) R E B (slabNormalNumerator B d D) X)

/-- Upper acceptance combines retention, enclosure membership and the good-branch slot rule. -/
def integerUpperAccept (n s : ℕ) (B : ℕ → ℕ → ℤ) (V : ℕ → ℤ) (M : ℤ)
    (T : ℕ → ℤ) (slot : ℕ) : Prop :=
  integerCubeRetained n s M ∧ integerCubeOuter n s B (fun i => T i - V i) ∧
    (¬integerCubeGood n s B ∨ slot = 0)

/-- Lower acceptance adds good conditioning and strict inner membership to the same witness. -/
def integerLowerAccept (n s : ℕ) (B : ℕ → ℕ → ℤ) (V : ℕ → ℤ) (M : ℤ)
    (T : ℕ → ℤ) (slot : ℕ) : Prop :=
  integerUpperAccept n s B V M T slot ∧ integerCubeGood n s B ∧
    inverseInnerTest B (coordinateDimension n) (predicateDenominator n s)
      (predicateRadiusNum n s) (predicateErrorNum n s) (fun i => T i - V i)

end Sandwich
