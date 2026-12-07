import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.PaddedTree
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Arithmetic.ScaledPolynomialProductArm
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.FractionRecords

/-! # The addressed real-root splitting stage for an already normalized polynomial -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- Parameters fixed before reading the real polynomial's coefficient words. -/
structure NeffRealSplitShape where
  /-- The degree and precision parameters of the real split tree. -/
  budget : NeffRecursionBudget
  /-- The magnitude width of the numerator coefficients and the common denominator. -/
  inputBits : ℕ

/-- The compact shape contains the four budget fields and the input magnitude width. -/
def NeffRealSplitShape.encode (s : NeffRealSplitShape) : List Bool :=
  pair s.budget.initialDegree.bits (pair s.budget.radiusBits.bits
    (pair s.budget.clearanceBits.bits (pair s.budget.matchingBits.bits s.inputBits.bits)))

/-- The logarithmic size gives the resource scale for the connection directory. -/
def NeffRealSplitShape.parameterSize (s : NeffRealSplitShape) : ℕ :=
  1 + s.budget.initialDegree.size + s.budget.radiusBits.size + s.budget.clearanceBits.size +
    s.budget.matchingBits.size + s.inputBits.size

/-- The uniform depth is the one in the proved split-tree approximation. -/
def NeffRealSplitShape.treeDepth (s : NeffRealSplitShape) : ℕ :=
  24 * (s.budget.initialDegree.log2 + 1)

/-- A full binary layer keeps inactive leaves in their original positions. -/
def NeffRealSplitShape.leafCount (s : NeffRealSplitShape) : ℕ :=
  2 ^ s.treeDepth

/-- A common-denominator record is real and fits the input's magnitude and degree caps. -/
def NeffRealSplitShape.Fits (s : NeffRealSplitShape) (p : GaussianScaledPolynomial) : Prop :=
  p.numerator.natDegree ≤ s.budget.initialDegree ∧ p.denominator < 2 ^ s.inputBits ∧
    ∀ j, (p.numerator.coeff j).im = 0 ∧ (p.numerator.coeff j).re.natAbs < 2 ^ s.inputBits

/-- Interpret the real numerator words of the common-denominator input. -/
noncomputable def NeffRealSplitShape.polynomial (s : NeffRealSplitShape)
    (p : GaussianScaledPolynomial) :
    Polynomial ℚ :=
  ∑ j : Fin (s.budget.initialDegree + 1), Polynomial.monomial j.val (p.readCoeff j.val).value.re

/-- The reference leaves occur in left-to-right order. Only linear leaves are active. -/
noncomputable def NeffRealSplitShape.leaf (s : NeffRealSplitShape) (p : GaussianScaledPolynomial)
    (i : Fin s.leafCount) : Option ℚ :=
  neffLinearLeaf ((paddedBinaryLayer (neffPaddedChildren s.budget.split) (s.polynomial p)
    s.treeDepth).getD i.val 1)

/-- The active bit precedes each real, imaginary and positive-denominator word. -/
abbrev neffRealSplitRecordWidth (q : ℕ) : ℕ := 1 + 3 * 2 ^ q

/-- Unused slots have all-zero output. Active slots use the shared fraction layout. -/
def neffRealSplitRecordBit {q : ℕ} (record : Option GaussianFraction) (j : Fin
    (neffRealSplitRecordWidth q)) : Bool :=
  match record with
  | none => false
  | some z => if h : j.val = 0 then true else
      gaussianFractionRecordBits (q := q) z ⟨j.val - 1, by
        have hj : j.val < 1 + 3 * 2 ^ q := j.isLt
        omega⟩

/-- A uniform circuit realizes the real split tree from a normalized input to the padded
rational approximants, with exact bit values and no signed overflow at the interface. -/
def NeffRealSplitSchedule : Prop :=
  ∃ (wordExponent : List Bool → ℕ) (family : List Bool → LayerSchedule) (constant power : ℕ),
    UnaryFn wordExponent ∧ LayerDirectory family ∧ 0 < constant ∧
    ∀ s : NeffRealSplitShape,
      let q := wordExponent s.encode
      let S := family s.encode
      let cap := constant * s.parameterSize ^ power
      ∃ hLiteral : S.literalCount = scaledPolynomialRecordWidth q,
        S.resultCount = s.leafCount * neffRealSplitRecordWidth q ∧
        s.budget.initialDegree < 2 ^ q ∧ s.inputBits < 2 ^ q ∧
        q ≤ cap ∧ S.depth ≤ cap ∧ S.width ≤ 2 ^ cap ∧
        ∀ (p : GaussianScaledPolynomial) (radius separation : ℝ),
          s.Fits p → s.budget.Guard radius separation →
          s.budget.Valid radius separation (s.polynomial p) →
          ∃ records : Fin s.leafCount → Option GaussianFraction,
            (∀ i, (records i).map (fun z => z.value.re) = s.leaf p i) ∧
            (∀ i z, records i = some z →
              z.imag = 0 ∧ z.real.natAbs < 2 ^ (2 ^ q - 1) ∧ z.denominator < 2 ^ (2 ^ q - 1)) ∧
            ∀ (i : Fin s.leafCount) (j : Fin (neffRealSplitRecordWidth q)),
              S.contents (fun k => scaledPolynomialRecordBits p (Fin.cast hLiteral k)) S.depth
                (i.val * neffRealSplitRecordWidth q + j.val) = neffRealSplitRecordBit (records i) j

end RelativizedClasses
