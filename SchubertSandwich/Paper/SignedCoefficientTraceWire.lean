import SchubertSandwich.Paper.SignedCoefficientTraceWords
import SchubertSandwich.Encodings.FixedFields

/-! # Bitstring certificates for signed divided differences

Each row holds its branch choice, cumulative sign, and current exponents. The last
row's unused branch field is zero. Every read is bounded by the declared rank.
-/

namespace Sandwich

open Encodings Complexity LinearProgramming

/-- The first value outside the permitted branch and exponent interval. -/
def dividedFieldLimit (n : ℕ) : ℕ := 2 * n + 2

/-- Field width leaves room for all valid values and the out-of-range sentinel. -/
theorem dividedFieldLimit_lt (n : ℕ) : dividedFieldLimit n < 2 ^ sortingWidth n := by
  have h := (Nat.lt_two_pow_self : n < 2 ^ n)
  simp only [dividedFieldLimit, sortingWidth, pow_succ]
  omega

/-- The number of binary fields in an execution word's checkpoint string. -/
def dividedPhaseFields (n length : ℕ) : ℕ := (length + 1) * (n + 2)

/-- The exact bit length for one phase and its final state. -/
def dividedPhaseBits (n length : ℕ) : ℕ := dividedPhaseFields n length * sortingWidth n

/-- Read a phase field, saturating excessive unsigned values at the first invalid value. -/
def dividedPhaseCell (n : ℕ) (bits : List Bool) (row col : ℕ) : ℕ :=
  min (fixedFieldValue (sortingWidth n) bits (row * (n + 2) + col)) (dividedFieldLimit n)

/-- A checkpoint field is readable as a unary value in polynomial time. -/
theorem dividedPhaseCell_unary {N R C : List Bool → ℕ} {B : List Bool → List Bool}
    (hN : UnaryFn N) (hB : B ∈ FP) (hR : UnaryFn R) (hC : UnaryFn C) :
    UnaryFn (fun z => dividedPhaseCell (N z) (B z) (R z) (C z)) := by
  have hw := hN.add (UnaryFn.const 2)
  have hi := (hR.mul hw).add hC
  have hcap := ((UnaryFn.const 2).mul hN).add (UnaryFn.const 2)
  simpa only [dividedPhaseCell, fixedFieldValue, LinearProgramming.binValLE_eq_fromBitsLE,
    sortingWidth,
    dividedFieldLimit] using UnaryFn.fromBitsLE_min (blockOf_mem_FP hw hB hi) hcap

/-- Local transition constraints for one adjacent divided difference. -/
def DividedPhaseStepCheck (n p j : ℕ) (bits : List Bool) : Prop :=
  let get := dividedPhaseCell n bits
  let a := get j (p + 2)
  let b := get j (p + 1 + 2)
  let k := get j 0
  let ascending := decide (a < b)
  k < (if b < a then a - b else b - a) ∧
    get (j + 1) 1 = (Bool.xor (decide (get j 1 = 1)) ascending).toNat ∧
    ∀ i < n, get (j + 1) (i + 2) =
      if i = p + 1 then (if b < a then b + k else b - 1 - k)
      else if i = p then (if b < a then a - 1 - k else a + k)
      else get j (i + 2)

/-- The phase uses bounded fields and follows the adjacent step at every row. -/
def DividedPhaseChecked (word : Fin 3) (z bits : List Bool) : Prop :=
  let n := inputDimension z
  let len := dividedWordLength word z
  bits.length = dividedPhaseBits n len ∧
    dividedPhaseCell n bits len 0 = 0 ∧
    (∀ row < len + 1, dividedPhaseCell n bits row 1 ≤ 1 ∧
      (∀ i < n, dividedPhaseCell n bits row (i + 2) < dividedFieldLimit n)) ∧
    ∀ j < len, dividedPhaseCell n bits j 0 < 2 * n + 1 ∧
      DividedPhaseStepCheck n (dividedWordLabel word z j) j bits

end Sandwich
