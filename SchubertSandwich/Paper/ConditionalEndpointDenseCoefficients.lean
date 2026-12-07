import SchubertSandwich.Paper.ConditionalEndpointWireAddresses
import SchubertSandwich.Paper.ConditionalEndpointSparseWords
import SchubertSandwich.Paper.ConditionalDecoder.SlabDerivativeCoefficient
import SchubertSandwich.Paper.ConditionalDecoder.SlabAtomRouter

/-! # Coefficients of the low-degree chart conditions -/

namespace Sandwich

open MvPolynomial PolynomialSystems

variable {v slot : ℕ}

local notation "term" => denseMonomial v 3 slot

/-- A constant coefficient is present exactly at address zero. -/
theorem endpointDenseCoeff_C (fits : slot < 3 ^ v) (z : ℤ) :
    (C z : MvPolynomial (Fin v) ℤ).coeff term = if slot = 0 then z else 0 := by
  classical
  rw [coeff_C]
  simp only [eq_comm (a := (0 : Fin v →₀ ℕ)), qeDenseMonomial_zero_iff _ _ fits]

/-- The constant one is the case of a unit mantissa at address zero. -/
theorem endpointDenseCoeff_one (fits : slot < 3 ^ v) :
    (1 : MvPolynomial (Fin v) ℤ).coeff term = if slot = 0 then 1 else 0 := by
  simpa only [map_one] using endpointDenseCoeff_C fits 1

/-- Read the single nonzero position of a variable. -/
theorem endpointDenseCoeff_X (fits : slot < 3 ^ v) (i : Fin v) :
    (X i : MvPolynomial (Fin v) ℤ).coeff term = if slot = 3 ^ i.val then 1 else 0 := by
  classical
  rw [coeff_X]
  simp only [eq_comm (a := Finsupp.single i 1), endpointDenseMonomial_linear fits]

/-- A product contributes at the sum of two places in radix three. -/
theorem endpointDenseCoeff_X_mul (fits : slot < 3 ^ v) (i j : Fin v) :
    (X i * X j : MvPolynomial (Fin v) ℤ).coeff term =
      if slot = 3 ^ i.val + 3 ^ j.val then 1 else 0 := by
  classical
  rw [coeff_mulX_wire, quadraticWireCoefficient]
  simp only [eq_comm (a := Finsupp.single i 1 + Finsupp.single j 1),
    endpointDenseMonomial_quadratic fits]

/-- A square is the repeated-wire case of the same address test. -/
theorem endpointDenseCoeff_X_square (fits : slot < 3 ^ v) (i : Fin v) :
    ((X i : MvPolynomial (Fin v) ℤ) ^ 2).coeff term =
      if slot = 3 ^ i.val + 3 ^ i.val then 1 else 0 := by
  rw [pow_two, endpointDenseCoeff_X_mul fits]

/-- Multiplying a squared wire by a fixed coefficient changes its mantissa only. -/
theorem endpointDenseCoeff_scaledSquare (fits : slot < 3 ^ v) (i : Fin v) (z : ℤ) :
    (C z * X i ^ 2 : MvPolynomial (Fin v) ℤ).coeff term =
      if slot = 3 ^ i.val + 3 ^ i.val then z else 0 := by
  rw [coeff_C_mul, endpointDenseCoeff_X_square fits]
  split <;> simp

/-- The signed bit of an unshifted mantissa is its ordinary integer coefficient bit. -/
theorem endpointStaticReply_read (z : ℤ) (bit : ℕ) :
    staticSlabCoefficientReply (smallShiftWord z 0) bit.bits =
      [false, signedCoefficientBit z bit] := by
  unfold smallShiftWord
  rw [staticSlabCoefficientReply_spec, ← ShiftedCoefficient.read_spec]
  simp [ShiftedCoefficient.value]

/-- The target row is an indexed sum of matching products of one normal and one gate wire. -/
theorem endpointDenseCoeff_row {ι : Type*} {d : ℕ} (p : TargetRationalProgram ι)
    (name : TargetSlabWires (d := d) p → Fin v) (Dout : Fin d → ι → Fin p.size)
    (j : ι) (fits : slot < 3 ^ v) :
    (rename name (integralSlabRow p Dout j)).coeff term =
      ∑ i : Fin d, if slot = 3 ^ (name (.inl (.inr (.inl i)))).val +
        3 ^ (name (.inr (Dout i j))).val then 1 else 0 := by
  classical
  unfold integralSlabRow
  simp only [map_sum, map_mul, rename_X, coeff_sum, endpointDenseCoeff_X_mul fits]

end Sandwich
