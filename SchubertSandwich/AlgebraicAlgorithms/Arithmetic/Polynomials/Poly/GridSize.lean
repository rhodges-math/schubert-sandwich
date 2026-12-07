import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Integer.PolynomialGrid
import SchubertSandwich.PolynomialSystems.Elimination.ExponentialBounds

/-! # Word and step bounds for parallel grid evaluation -/

namespace RelativizedClasses

open PolynomialSystems
open WithinExponent

/-- The power bank width fits in exponent `4 * q + 5`. -/
theorem powerBank_width_le (q : ℕ) : WithinExponent (4 * q + 5) (powerBank q).width := by
  have hn : WithinExponent q (2 ^ q) := le_rfl
  have hp := hn.mul (powerSchedule_width_le q 0 q)
  change WithinExponent (4 * q + 5) (max (2 ^ q) (2 ^ q * (powerSchedule q 0 q).width))
  exact max_le (hn.mono (by omega)) (hp.mono (by omega))

/-- Compute the power bank depth exactly from the unary word exponent. -/
theorem powerBank_depth (q : ℕ) : (powerBank q).depth = 2 + q * (2 + q * (2 * q + 9)) := by
  change 0 + (1 + (powerSchedule q 0 q).depth) = _
  rw [powerSchedule_depth]
  omega

private theorem polynomialEvalFrame_width_le (q : ℕ) :
    WithinExponent (4 * q + 6) (polynomialEvalFrame q).width := by
  have hN : WithinExponent q (2 ^ q) := le_rfl
  have hC := hN.mul hN
  change WithinExponent (4 * q + 6) (max (2 ^ q + 2 ^ q * 2 ^ q) ((powerBank q).width + 2 ^
    q * 2 ^ q))
  exact max_le ((hN.add hC).mono (by omega)) (((powerBank_width_le q).add hC).mono (by omega))

/-- The polynomial evaluation width fits in exponent `6 * q + 6`. -/
theorem polynomialEvalSchedule_width_le (q : ℕ) :
    WithinExponent (6 * q + 6) (polynomialEvalSchedule q).width := by
  have hN : WithinExponent q (2 ^ q) := le_rfl
  have hProd := (hN.mul hN).mul (wordProductBank_width_le q q)
  have hSum' : WithinExponent (3 * q + 4) (wordSumSchedule q).width := by
    change WithinExponent (3 * q + 4) (2 ^ q * (carryAdderSchedule q).width)
    exact (hN.mul (carryAdder_width_le q)).mono (by omega)
  have hSum := hN.mul hSum'
  change WithinExponent (6 * q + 6)
    (max (max (polynomialEvalFrame q).width ((2 ^ q * 2 ^ q) * (wordProductBank q q).width))
      (2 ^ q * (wordSumSchedule q).width))
  exact max_le (max_le ((polynomialEvalFrame_width_le q).mono (by omega)) (hProd.mono (by omega)))
    (hSum.mono (by omega))

/-- Compute the evaluation clock from the power stage and the modular products and sums. -/
theorem polynomialEvalSchedule_depth (q : ℕ) :
    (polynomialEvalSchedule q).depth =
      5 + 2 * (q * (2 + q * (2 * q + 9))) + q * (2 * q + 9) := by
  change (0 + (1 + (powerBank q).depth)) + (1 + (wordProductBank q q).depth) +
    (1 + (wordSumSchedule q).depth) = _
  rw [powerBank_depth, wordProductBank_depth, wordSumSchedule_depth]
  ring

/-- Replicating the evaluation schedule at every grid point increases the width exponent by the word
exponent. -/
theorem integerPolynomialGrid_width_le (q : ℕ) :
    WithinExponent (7 * q + 6) (integerPolynomialGrid q).width := by
  have hN : WithinExponent q (2 ^ q) := le_rfl
  change WithinExponent (7 * q + 6)
    (max (2 ^ q * 2 ^ q) (2 ^ q * (polynomialEvalSchedule q).width))
  exact max_le ((hN.mul hN).mono (by omega)) ((hN.mul (polynomialEvalSchedule_width_le q)).mono
    (by omega))

/-- The integer grid clock is the evaluation clock plus one initial routing layer. -/
theorem integerPolynomialGrid_depth (q : ℕ) :
    (integerPolynomialGrid q).depth =
      6 + 2 * (q * (2 + q * (2 * q + 9))) + q * (2 * q + 9) := by
  change 0 + (1 + (polynomialEvalSchedule q).depth) = _
  rw [polynomialEvalSchedule_depth]
  omega

end RelativizedClasses
