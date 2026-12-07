import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.Symbolic.Arithmetic
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Symbolic.EndpointHeight
import SchubertSandwich.PolynomialSystems.Elimination.MvPolynomialMagnitude
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Signed.WordCapacity

/-! # An address width for all matrices with bounded order and coefficient height -/

namespace RelativizedClasses

open PolynomialSystems WithinExponent

/-- The bound is in bits, including the magnitude of evaluating on the full radix grid. -/
abbrev sturmTaggedSampleBits (order coefficientBits gridCount : ℕ) : ℕ :=
  order * order + coefficientBits * order + gridCount ^ 2

/-- The sample-height bit bound for a tagged determinant is polynomial-time computable from its
order, coefficient height and grid count. -/
theorem sturmTaggedSampleBits_directory {order coefficientBits gridCount : List Bool → ℕ}
    (ho : DirectoryNat order) (hw : DirectoryNat coefficientBits) (hg : DirectoryNat gridCount) :
    DirectoryNat (fun x => sturmTaggedSampleBits (order x) (coefficientBits x) (gridCount x)) := by
  simpa only [sturmTaggedSampleBits, pow_two] using ((ho.mul ho).add (hw.mul ho)).add (hg.mul hg)

/-- The word width for determinant interpolation is polynomial-time computable from the grid count
and sample-height bound. -/
theorem sturmTaggedGridWidth_directory {gridCount sampleBits : List Bool → ℕ}
    (hg : DirectoryNat gridCount) (hs : DirectoryNat sampleBits) :
    DirectoryNat (fun x => integerGridDeterminantWidth (gridCount x) (sampleBits x)) :=
  ((hg.add (hg.mul hg)).add hs).mul hg

/-- If the order, coefficient width and grid count fit exponent (a), the sample-height bound fits
exponent (2a+2). -/
theorem sturmTaggedSampleBits_le {a order coefficientBits gridCount : ℕ}
    (ho : WithinExponent a order) (hw : WithinExponent a coefficientBits) (hg : WithinExponent
      a gridCount) :
    WithinExponent (2 * a + 2) (sturmTaggedSampleBits order coefficientBits gridCount) := by
  apply (((ho.mul ho).add (hw.mul ho)).add (hg.pow 2)).mono
  omega

/-- If the input dimensions fit exponent (a), the determinant interpolation width fits exponent
(3a+3). -/
theorem sturmTaggedGridWidth_le {a order coefficientBits gridCount : ℕ}
    (ho : WithinExponent a order) (hw : WithinExponent a coefficientBits) (hg : WithinExponent
      a gridCount) :
    WithinExponent (3 * a + 3)
      (integerGridDeterminantWidth gridCount (sturmTaggedSampleBits order coefficientBits
        gridCount)) := by
  apply (((hg.add (hg.mul hg)).add (sturmTaggedSampleBits_le ho hw hg)).mul hg).mono
  omega

/-- A single linear increase of the address exponent accommodates the
interpolation and signed division registers. -/
theorem sturmTaggedDivisionCapacity_lt {a order coefficientBits gridCount : ℕ}
    (ho : WithinExponent a order) (hw : WithinExponent a coefficientBits) (hg : WithinExponent
      a gridCount) :
    let width := integerGridDeterminantWidth gridCount (sturmTaggedSampleBits order coefficientBits
      gridCount)
    fixedScaleDivisionCapacity (width + 1) width < 2 ^ (6 * a + 9) := by
  intro width
  have h := sturmTaggedGridWidth_le ho hw hg
  have hThree : WithinExponent 2 3 := by decide
  have hW : WithinExponent (3 * a + 4) (width + 3) := (h.add hThree).mono (by omega)
  have hCap : fixedScaleDivisionCapacity (width + 1) width ≤ (width + 3) ^ 2 := by
    unfold fixedScaleDivisionCapacity
    nlinarith
  have hPow : WithinExponent (6 * a + 8) ((width + 3) ^ 2) := (hW.pow 2).mono (by omega)
  exact (hCap.trans hPow).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))

/-- The exponent also bounds the integer coefficients of a cleared remainder test. -/
def sturmClearedWeightBits (order coefficientBits : ℕ) : ℕ :=
  2 * (order * order + coefficientBits * order + order + coefficientBits + 2)

private theorem sturmClearedWeight_le (order coefficientBits : ℕ) :
    WithinExponent (sturmClearedWeightBits order coefficientBits)
      (SymbolicSturmRow.remainderWeightBound order (2 ^ coefficientBits) ^ 2) := by
  have hB : WithinExponent coefficientBits (2 ^ coefficientBits) := le_rfl
  have hO := WithinExponent.self order
  have hPow := hB.pow order
  have hF := hO.factorial
  have h := (hB.add ((hPow.mul hB).add ((hO.mul (hF.mul hPow)).mul hB))).pow 2
  apply h.mono
  unfold sturmClearedWeightBits
  omega

end RelativizedClasses
