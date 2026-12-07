import SchubertSandwich.Paper.DyadicPointEvaluation
import SchubertSandwich.Paper.IntegerCoefficientFP

/-!
# General dyadic outputs for the coordinate map and branch marker

The same framed matrix-jet scalar programs supply every value, Jacobian and Hessian entry.
The canonical target decoder and trace-jet producer assemble rational outputs at one extra
denominator bit, with the marker constant included only for value components.
-/

noncomputable section

namespace Sandwich

open Encodings Complexity LinearProgramming DyadicEvaluation

attribute [local irreducible] inputDimension inputWordLength inputWordLabel inputOccurrenceCount
  tailWord tailOccurrenceOffset factorStreamLength firstWordQuery streamIsPhase streamIsAdjoint
  streamActive streamRadial streamAngular

/-- One scalar magnitude budget covers both matrix streams. -/
def dyadicMapScalarBudget (z : List Bool) (a L : ℕ) : ℕ :=
  rotationProductWidth a L (inputDimension z) (factorStreamLength false z) +
    rotationProductWidth a L (inputDimension z) (factorStreamLength true z)

/-- One working width holds matrix programs and all assembled target/marker components. -/
def dyadicMapWorkingWidth (z : List Bool) (a L : ℕ) : ℕ :=
  dyadicPointWorkingWidth false z a L + dyadicPointWorkingWidth true z a L +
    4 * inputDimension z + 2 * a + 4 * dyadicMapScalarBudget z a L + 32

/-- Every coordinate-map jet component has this integer numerator. -/
def dyadicCoordinateNumerator (z : List Bool) (exponent a L : ℕ) (point : List Bool)
    (component row : ℕ) : ℤ :=
  integerTargetNumerator (inputDimension z)
    (fun third => dyadicPointEntryNumerator false third z exponent a L point component)
    (fun third => dyadicPointEntryNumerator true third z exponent a L point component) row

/-- Every marker jet component has this integer numerator. -/
def dyadicMarkerNumerator (z : List Bool) (exponent a L : ℕ) (point : List Bool)
    (component : ℕ) : ℤ :=
  integerTraceJetNumerator (inputDimension z) a component
    (fun third => dyadicPointEntryNumerator false third z exponent a L point component)

/-- Both scalar magnitude budgets are polynomial-time unary quantities. -/
theorem dyadicMapScalarBudget_unary {Z : List Bool → List Bool} {A L : List Bool → ℕ}
    (hZ : Z ∈ FP) (hA : UnaryFn A) (hL : UnaryFn L) :
    UnaryFn fun z => dyadicMapScalarBudget (Z z) (A z) (L z) :=
  (rotationProductWidth_unary hA hL (inputDimension_unary hZ)
    (factorStreamLength_unary false hZ)).add
      (rotationProductWidth_unary hA hL (inputDimension_unary hZ)
        (factorStreamLength_unary true hZ))

/-- The common map/marker working width is polynomial-time in unary. -/
theorem dyadicMapWorkingWidth_unary {Z : List Bool → List Bool} {A L : List Bool → ℕ}
    (hZ : Z ∈ FP) (hA : UnaryFn A) (hL : UnaryFn L) :
    UnaryFn fun z => dyadicMapWorkingWidth (Z z) (A z) (L z) :=
  (((((dyadicPointWorkingWidth_unary false hZ hA hL).add
    (dyadicPointWorkingWidth_unary true hZ hA hL)).add
    ((UnaryFn.const 4).mul (inputDimension_unary hZ))).add ((UnaryFn.const 2).mul hA)).add
    ((UnaryFn.const 4).mul (dyadicMapScalarBudget_unary hZ hA hL))).add (UnaryFn.const 32)

/-- The common width contains either matrix scalar program. -/
theorem dyadicMapWorkingWidth_ge_point (third : Bool) (z : List Bool) (a L : ℕ) :
    dyadicPointWorkingWidth third z a L ≤ dyadicMapWorkingWidth z a L := by
  cases third <;> dsimp only [dyadicMapWorkingWidth] <;> omega

private theorem scalar_bound (imag third : Bool) (z : List Bool) (exponent a L : ℕ)
    (point : List Bool) (c i j : ℕ) (hexponent : exponent ≤ L) :
    |dyadicPointEntryNumerator imag third z exponent a L point c i j| ≤
      (2 : ℤ) ^ dyadicMapScalarBudget z a L := by
  refine (dyadicPointEntryNumerator_abs_le imag third z exponent a L point c i j hexponent).trans
    (pow_le_pow_right₀ (by norm_num) ?_)
  cases third <;> dsimp only [dyadicMapScalarBudget] <;> omega

/-- Assembled coordinate jet numerators fit the common arithmetic word. -/
theorem dyadicCoordinateNumerator_fits (z : List Bool) (exponent a L : ℕ) (point : List Bool)
    (c row : ℕ) (hexponent : exponent ≤ L) :
    Fits (dyadicMapWorkingWidth z a L) (dyadicCoordinateNumerator z exponent a L point c row) := by
  have h := integerTargetNumerator_abs_le (inputDimension z) (dyadicMapScalarBudget z a L)
    (fun third => dyadicPointEntryNumerator false third z exponent a L point c)
    (fun third => dyadicPointEntryNumerator true third z exponent a L point c)
    (fun third i j => scalar_bound false third z exponent a L point c i j hexponent)
    (fun third i j => scalar_bound true third z exponent a L point c i j hexponent) row
  apply fits_of_abs_le_two_pow h
  dsimp only [dyadicMapWorkingWidth]
  omega

/-- Assembled marker jet numerators fit the same arithmetic word. -/
theorem dyadicMarkerNumerator_fits (z : List Bool) (exponent a L : ℕ) (point : List Bool)
    (c : ℕ) (hexponent : exponent ≤ L) :
    Fits (dyadicMapWorkingWidth z a L) (dyadicMarkerNumerator z exponent a L point c) := by
  have h := integerTraceJetNumerator_abs_le (inputDimension z) a (dyadicMapScalarBudget z a L) c
    (fun third => dyadicPointEntryNumerator false third z exponent a L point c)
    (fun third i j => scalar_bound false third z exponent a L point c i j hexponent)
  apply fits_of_abs_le_two_pow h
  dsimp only [dyadicMapWorkingWidth]
  omega

/-- The common coordinate/marker dyadic denominator fits the same arithmetic word. -/
theorem dyadicMapDenominator_fits (z : List Bool) (a L : ℕ) :
    Fits (dyadicMapWorkingWidth z a L) ((2 : ℤ) ^ (a + 2)) := by
  apply fits_of_abs_le_two_pow (by rw [abs_of_nonneg (by positivity)])
  dsimp only [dyadicMapWorkingWidth]
  omega

/-- Coordinate-map jet numerator queries are polynomial-time. -/
theorem dyadicCoordinateNumerator_wordFn
    {Z Point : List Bool → List Bool} {E A L C R : List Bool → ℕ}
    (hZ : Z ∈ FP) (hPoint : Point ∈ FP) (hE : UnaryFn E) (hA : UnaryFn A)
    (hL : UnaryFn L) (hC : UnaryFn C) (hR : UnaryFn R) (hexponent : ∀ z, E z ≤ L z) :
    WordFn (fun z => dyadicMapWorkingWidth (Z z) (A z) (L z)) fun z =>
      dyadicCoordinateNumerator (Z z) (E z) (A z) (L z) (Point z) (C z) (R z) := by
  have hW := dyadicMapWorkingWidth_unary hZ hA hL
  apply integerTargetNumerator_wordFn
    (N := fun z => inputDimension (Z z))
    (Re := fun z third => dyadicPointEntryNumerator false third (Z z) (E z) (A z) (L z)
      (Point z) (C z))
    (Im := fun z third => dyadicPointEntryNumerator true third (Z z) (E z) (A z) (L z)
      (Point z) (C z)) hW (inputDimension_unary hZ) hR
  · intro third I J hI hJ
    exact dyadicPointEntryNumerator_wordFn false third hZ hPoint hE hA hL hW hC hI hJ
      hexponent (fun z => dyadicMapWorkingWidth_ge_point third (Z z) (A z) (L z))
  · intro third I J hI hJ
    exact dyadicPointEntryNumerator_wordFn true third hZ hPoint hE hA hL hW hC hI hJ
      hexponent (fun z => dyadicMapWorkingWidth_ge_point third (Z z) (A z) (L z))

/-- Branch-marker jet numerator queries are polynomial-time. -/
theorem dyadicMarkerNumerator_wordFn
    {Z Point : List Bool → List Bool} {E A L C : List Bool → ℕ}
    (hZ : Z ∈ FP) (hPoint : Point ∈ FP) (hE : UnaryFn E) (hA : UnaryFn A)
    (hL : UnaryFn L) (hC : UnaryFn C) (hexponent : ∀ z, E z ≤ L z) :
    WordFn (fun z => dyadicMapWorkingWidth (Z z) (A z) (L z)) fun z =>
      dyadicMarkerNumerator (Z z) (E z) (A z) (L z) (Point z) (C z) := by
  have hW := dyadicMapWorkingWidth_unary hZ hA hL
  have hentry (third : Bool) :
      WordFn (fun y => dyadicMapWorkingWidth (Z (pairFst y)) (A (pairFst y)) (L (pairFst y)))
        fun y => dyadicPointEntryNumerator false third (Z (pairFst y)) (E (pairFst y))
          (A (pairFst y)) (L (pairFst y)) (Point (pairFst y)) (C (pairFst y))
          (pairSnd y).length (pairSnd y).length :=
    dyadicPointEntryNumerator_wordFn false third
      (mem_FP_comp pairFst_mem_FP hZ) (mem_FP_comp pairFst_mem_FP hPoint)
      (hE.comp pairFst_mem_FP) (hA.comp pairFst_mem_FP) (hL.comp pairFst_mem_FP)
      (hW.comp pairFst_mem_FP) (hC.comp pairFst_mem_FP) UnaryFn.idx UnaryFn.idx
      (fun y => hexponent (pairFst y)) (fun y => dyadicMapWorkingWidth_ge_point third
        (Z (pairFst y)) (A (pairFst y)) (L (pairFst y)))
  exact integerTraceJetNumerator_wordFn
    (N := fun z => inputDimension (Z z)) (A := A) (C := C)
    (Re := fun z third => dyadicPointEntryNumerator false third (Z z) (E z) (A z) (L z)
      (Point z) (C z)) hW (inputDimension_unary hZ) hA hC (hentry false) (hentry true)

/-- Rational output for a coordinate value or derivative entry. -/
def dyadicCoordinateWords (z : List Bool) (exponent a L : ℕ) (point : List Bool)
    (component row : ℕ) : List Bool :=
  rationalWords (dyadicMapWorkingWidth z a L)
    (dyadicCoordinateNumerator z exponent a L point component row) ((2 : ℤ) ^ (a + 2))

/-- Rational output for a branch-marker value or derivative entry. -/
def dyadicMarkerWords (z : List Bool) (exponent a L : ℕ) (point : List Bool)
    (component : ℕ) : List Bool :=
  rationalWords (dyadicMapWorkingWidth z a L)
    (dyadicMarkerNumerator z exponent a L point component) ((2 : ℤ) ^ (a + 2))

/-- Every value, first and second coordinate-map output is polynomial-time. -/
theorem dyadicCoordinateWords_mem_FP
    {Z Point : List Bool → List Bool} {E A L C R : List Bool → ℕ}
    (hZ : Z ∈ FP) (hPoint : Point ∈ FP) (hE : UnaryFn E) (hA : UnaryFn A)
    (hL : UnaryFn L) (hC : UnaryFn C) (hR : UnaryFn R) (hexponent : ∀ z, E z ≤ L z) :
    (fun z => dyadicCoordinateWords (Z z) (E z) (A z) (L z) (Point z) (C z) (R z)) ∈ FP :=
  rationalWords_mem_FP
    (dyadicCoordinateNumerator_wordFn hZ hPoint hE hA hL hC hR hexponent)
    ((WordFn.const (dyadicMapWorkingWidth_unary hZ hA hL) 2).pow (hA.add (UnaryFn.const 2)))

/-- Every value, first and second marker output is polynomial-time. -/
theorem dyadicMarkerWords_mem_FP
    {Z Point : List Bool → List Bool} {E A L C : List Bool → ℕ}
    (hZ : Z ∈ FP) (hPoint : Point ∈ FP) (hE : UnaryFn E) (hA : UnaryFn A)
    (hL : UnaryFn L) (hC : UnaryFn C) (hexponent : ∀ z, E z ≤ L z) :
    (fun z => dyadicMarkerWords (Z z) (E z) (A z) (L z) (Point z) (C z)) ∈ FP :=
  rationalWords_mem_FP (dyadicMarkerNumerator_wordFn hZ hPoint hE hA hL hC hexponent)
    ((WordFn.const (dyadicMapWorkingWidth_unary hZ hA hL) 2).pow (hA.add (UnaryFn.const 2)))

/-- Decoding the coordinate output gives exactly its common-denominator numerator. -/
theorem dyadicCoordinateWords_value (z : List Bool) (exponent a L : ℕ) (point : List Bool)
    (c row : ℕ) (hexponent : exponent ≤ L) :
    rationalWordValue (dyadicMapWorkingWidth z a L)
      (dyadicCoordinateWords z exponent a L point c row) =
        (dyadicCoordinateNumerator z exponent a L point c row : ℚ) / (2 : ℚ) ^ (a + 2) := by
  rw [dyadicCoordinateWords, rationalWords_value
    (dyadicCoordinateNumerator_fits _ _ _ _ _ _ _ hexponent)
    (dyadicMapDenominator_fits _ _ _), Int.cast_pow, Int.cast_ofNat]

/-- Decoding the marker output gives exactly its common-denominator numerator. -/
theorem dyadicMarkerWords_value (z : List Bool) (exponent a L : ℕ) (point : List Bool)
    (c : ℕ) (hexponent : exponent ≤ L) :
    rationalWordValue (dyadicMapWorkingWidth z a L)
      (dyadicMarkerWords z exponent a L point c) =
        (dyadicMarkerNumerator z exponent a L point c : ℚ) / (2 : ℚ) ^ (a + 2) := by
  rw [dyadicMarkerWords, rationalWords_value (dyadicMarkerNumerator_fits _ _ _ _ _ _ hexponent)
    (dyadicMapDenominator_fits _ _ _), Int.cast_pow, Int.cast_ofNat]

end Sandwich
