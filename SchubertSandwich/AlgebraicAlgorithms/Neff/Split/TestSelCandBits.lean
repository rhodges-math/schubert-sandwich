import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction.TestSelCandProg
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction2.TestSelCandSlots

/-! # Candidate bank: bit budget

`candU1`: coefficients of a translated component pair; `candDbits`: remainder determinants;
`candNbits`: remainder numerator coefficients; `candNB`: floor operands; `candU2`: evaluations. -/

namespace RelativizedClasses

/-- Bits of the shifted integer component coefficients. -/
def candU1 (d r c w : ℕ) : ℕ := 3 * d + w + (r + c + d + 2) * d

/-- Bits of the remainder determinants (`remainderDeterminantBits (2 * d) (candU1 ..)`). -/
def candDbits (d r c w : ℕ) : ℕ := (2 * d + candU1 d r c w) * (2 * d)

/-- Bits of the remainder numerator coefficients (`remainderNumeratorBits (2 * d) (candU1 ..)`). -/
def candNbits (d r c w : ℕ) : ℕ := 2 * d + candDbits d r c w + candU1 d r c w

/-- Bits of the floor numerator and denominator. -/
def candNB (d r c w : ℕ) : ℕ := 4 * candNbits d r c w + r + 2 * c + 3 * d + w + 8

/-- Bits of an evaluation numerator at a point `x / 2 ^ c`, `|x| ≤ 2 ^ (r + c + 3)`. -/
def candU2 (d r c w : ℕ) : ℕ := 3 * d + w + (r + c + 3) * d

/-- The bit budget of the candidate bank. -/
def candBits (d r c w : ℕ) : ℕ :=
  64 * (candNB d r c w + c + 1) ^ 2 + 2 * candU2 d r c w + candDbits d r c w + d + r + c + 8

/-- The floor width. -/
def candFloorWidth (q : ℕ) : ℕ := 2 ^ (q / 2 - 2)

end RelativizedClasses
