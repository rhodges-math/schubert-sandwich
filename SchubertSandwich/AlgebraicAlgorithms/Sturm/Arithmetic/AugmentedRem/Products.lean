import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.AugmentedRem.Layout
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.DerivRows.Product
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.AugmentedRowDifferenceRead

/-! # Exact operands of the cleared remainder numerator -/

namespace RelativizedClasses

open PolynomialSystems Polynomial

private abbrev Coeff (vars : ℕ) := MvPolynomial (Fin vars) ℤ

private theorem sturmClearedProducts_reads {R : LayerSchedule} {q vars base count off : ℕ}
    {a b raw : SturmRowPrefixLayout} {p r : SymbolicSturmRow (Coeff vars)} {Q : Polynomial
      (Coeff vars)}
    {D : Coeff vars} (input : Fin R.literalCount → Bool)
    (hA : (a.shifted off).Reads q base count (R.contents input R.depth) p)
    (hB : (b.shifted off).Reads q base count (R.contents input R.depth) r)
    (hRaw : raw.Reads q base count (R.contents input R.depth) (⟨Q, D⟩ : SymbolicSturmRow
      (Coeff vars)))
    (hN : 1 < 2 ^ q) (hCount : count < 2 ^ q) :
    let size := sturmPackedRowWidth q count
    let slot := SturmRowPrefixLayout.packed q count 0
    let C := sturmConstantRowStage R q count raw.denominator
    let P := sturmMultiplyRowStage C q count (a.shifted (size + off)) slot
    let T := sturmMultiplyRowStage P q count (raw.shifted (size + size)) (b.shifted (size +
      (size + off)))
    slot.Reads q base count (T.contents input T.depth) ((⟨Q, D⟩ : SymbolicSturmRow (Coeff
      vars)).mul r) ∧
      (slot.shifted size).Reads q base count (T.contents input T.depth) (p.mul ⟨Polynomial.C D,
        D⟩) := by
  intro size slot C P T
  have hRC := sturmConstantRowStage_retained (S := R) (q := q) (count := count)
    (offset := raw.denominator) input
  have hConstant : slot.Reads q base count (C.contents input C.depth) (⟨Polynomial.C D,
    D⟩ : SymbolicSturmRow (Coeff vars)) :=
    sturmConstantRowStage_reads (S := R) (q := q) (base := base)
      (count := count) (offset := raw.denominator) input D hRaw.2
  have hp : (a.shifted (size + off)).Reads q base count (C.contents input C.depth) p := by
    simpa only [SturmRowPrefixLayout.shifted, Nat.add_assoc] using hA.shifted hRC
  have hLeft : slot.Reads q base count (P.contents input P.depth) (p.mul ⟨Polynomial.C D, D⟩) :=
    sturmMultiplyRowStage_reads (source := C) input hN hCount hp hConstant
  have hCP := sturmMultiplyRowStage_retained C q count (a.shifted (size + off)) slot input
  have hKeep (k : ℕ) : P.contents input P.depth (size + (size + k)) = R.contents input R.depth k :=
    (hCP (size + k)).trans (hRC k)
  have hQuotient : (raw.shifted (size + size)).Reads q base count (P.contents input P.depth)
      (⟨Q, D⟩ : SymbolicSturmRow (Coeff vars)) :=
    hRaw.shifted (fun k => by rw [Nat.add_assoc]; exact hKeep k)
  have hRight : (b.shifted (size + (size + off))).Reads q base count (P.contents input
    P.depth) r := by
    have hr := hB.shifted (fun k => by rw [Nat.add_assoc]; exact hKeep k)
    simpa only [SturmRowPrefixLayout.shifted, Nat.add_assoc] using hr
  exact ⟨sturmMultiplyRowStage_reads (source := P) input hN hCount hQuotient hRight, hLeft.shifted
    (sturmMultiplyRowStage_retained P q count (raw.shifted (size + size))
      (b.shifted (size + (size + off))) input)⟩

private theorem sturmRemainderProductPair_reads {R : LayerSchedule} {q vars base count off : ℕ}
    {a b raw : SturmRowPrefixLayout} {p r : SymbolicSturmRow (Coeff vars)} {Q : Polynomial
      (Coeff vars)}
    {D : Coeff vars} (input : Fin R.literalCount → Bool)
    (hA : (a.shifted off).Reads q base count (R.contents input R.depth) p)
    (hB : (b.shifted off).Reads q base count (R.contents input R.depth) r)
    (hRaw : raw.Reads q base count (R.contents input R.depth) (⟨Q, D⟩ : SymbolicSturmRow
      (Coeff vars)))
    (hN : 1 < 2 ^ q) (hCount : count < 2 ^ q) :
    let size := sturmPackedRowWidth q count
    let slot := SturmRowPrefixLayout.packed q count 0
    let T := sturmRemainderProductPair R q count off a b raw
    slot.Reads q base count (T.contents input T.depth) ((⟨Q, D⟩ : SymbolicSturmRow (Coeff
      vars)).mul r) ∧
      (slot.shifted size).Reads q base count (T.contents input T.depth) (p.mul ⟨Polynomial.C D,
        D⟩) :=
  sturmClearedProducts_reads input hA hB hRaw hN hCount

private theorem sturmRemainderSource_reads {S : LayerSchedule} {q vars base count sampleBits
    m n : ℕ}
    {a b : SturmRowPrefixLayout} {p r : SymbolicSturmRow (Coeff vars)}
    (input : Fin S.literalCount → Bool)
    (ha : a.Reads q base count (S.contents input S.depth) p)
    (hb : b.Reads q base count (S.contents input S.depth) r)
    (bounds : SturmPrefixArithmeticBounds q base count sampleBits ⟨true, m, n, 0⟩ p r)
    (hCount : count < 2 ^ q) :
    let tag : SturmMatrixTag := ⟨true, m, n, 0⟩
    let ec := base ^ vars
    let width := integerGridDeterminantWidth ec sampleBits
    let core := sturmRowArithmetic q tag count ec width
    let R := sturmPrefixedRowArithmetic S q tag count ec width a b
    (a.shifted core.width).Reads q base count (R.contents input R.depth) p ∧
      (b.shifted core.width).Reads q base count (R.contents input R.depth) r ∧
      (sturmRawQuotientLayout q).Reads q base count (R.contents input R.depth)
        ⟨symbolicSturmQuotient p.numerator r.numerator m n, symbolicSturmDivisor r.numerator
          m n⟩ := by
  intro tag ec width core R
  have hSaved : ∀ i, R.contents input R.depth (core.width + i) = S.contents input S.depth i :=
    sturmCarryAll_retained S core (sturmRowPairGate q count a b) input
  exact ⟨ha.shifted hSaved, hb.shifted hSaved, sturmRawQuotient_reads input ha hb bounds hCount⟩

private theorem sturmRemainderOperands_contents (S : LayerSchedule)
    (q count ec width m n : ℕ) (a b : SturmRowPrefixLayout) (input : Fin S.literalCount → Bool) :
    let tag : SturmMatrixTag := ⟨true, m, n, 0⟩
    let R := sturmPrefixedRowArithmetic S q tag count ec width a b
    let offset := (sturmRowArithmetic q tag count ec width).width
    let T := sturmRemainderProductPair R q count offset a b (sturmRawQuotientLayout q)
    let A := sturmRemainderOperands S q count ec width m n a b
    A.contents input A.depth = T.contents input T.depth := rfl

private theorem sturmRemainderOperands_fromRaw {S : LayerSchedule}
    {q vars base count sampleBits m n : ℕ} {a b : SturmRowPrefixLayout}
    {p r : SymbolicSturmRow (Coeff vars)} {Q : Polynomial (Coeff vars)} {D : Coeff vars}
    (input : Fin S.literalCount → Bool)
    (hSource : let tag : SturmMatrixTag := ⟨true, m, n, 0⟩
      let ec := base ^ vars
      let width := integerGridDeterminantWidth ec sampleBits
      let core := sturmRowArithmetic q tag count ec width
      let R := sturmPrefixedRowArithmetic S q tag count ec width a b
      (a.shifted core.width).Reads q base count (R.contents input R.depth) p ∧
        (b.shifted core.width).Reads q base count (R.contents input R.depth) r ∧
        (sturmRawQuotientLayout q).Reads q base count (R.contents input R.depth)
          (⟨Q, D⟩ : SymbolicSturmRow (Coeff vars)))
    (hN : 1 < 2 ^ q) (hCount : count < 2 ^ q) :
    let ec := base ^ vars
    let width := integerGridDeterminantWidth ec sampleBits
    let A := sturmRemainderOperands S q count ec width m n a b
    let slot := SturmRowPrefixLayout.packed q count 0
    slot.Reads q base count (A.contents input A.depth) ((⟨Q, D⟩ : SymbolicSturmRow (Coeff
      vars)).mul r) ∧
      (slot.shifted (sturmPackedRowWidth q count)).Reads q base count (A.contents input A.depth)
        (p.mul ⟨C D, D⟩) := by
  intro ec width A slot
  let tag : SturmMatrixTag := ⟨true, m, n, 0⟩
  let raw := sturmRawQuotientLayout q
  let core := sturmRowArithmetic q tag count ec width
  let R := sturmPrefixedRowArithmetic S q tag count ec width a b
  let T := sturmRemainderProductPair R q count core.width a b raw
  let rowSpec (read : ℕ → Bool) : Prop :=
    slot.Reads q base count read ((⟨Q, D⟩ : SymbolicSturmRow (Coeff vars)).mul r) ∧
      (slot.shifted (sturmPackedRowWidth q count)).Reads q base count read (p.mul ⟨C D, D⟩)
  have hR :
      (a.shifted core.width).Reads q base count (R.contents input R.depth) p ∧
      (b.shifted core.width).Reads q base count (R.contents input R.depth) r ∧
      raw.Reads q base count (R.contents input R.depth) ⟨Q, D⟩ := hSource
  have hP : rowSpec (T.contents input T.depth) := sturmRemainderProductPair_reads (R := R) (q := q)
    (vars := vars) (base := base) (count := count) (off := core.width) (a := a) (b := b)
    (raw := raw) (p := p) (r := r) (Q := Q) (D := D) input hR.1 hR.2.1 hR.2.2 hN hCount
  have hLink := sturmRemainderOperands_contents S q count ec width m n a b input
  dsimp only at hLink
  dsimp only [T, R, core, raw, tag] at hP
  dsimp only [A]
  exact Eq.mpr (congrArg rowSpec hLink) hP

/-- The two product packets compute the two terms in the cleared remainder. -/
theorem sturmRemainderOperands_reads {S : LayerSchedule} {q vars base count sampleBits m n : ℕ}
    {a b : SturmRowPrefixLayout} {p r : SymbolicSturmRow (Coeff vars)}
    (input : Fin S.literalCount → Bool)
    (ha : a.Reads q base count (S.contents input S.depth) p)
    (hb : b.Reads q base count (S.contents input S.depth) r)
    (bounds : SturmPrefixArithmeticBounds q base count sampleBits ⟨true, m, n, 0⟩ p r)
    (hN : 1 < 2 ^ q) (hCount : count < 2 ^ q) :
    let ec := base ^ vars
    let width := integerGridDeterminantWidth ec sampleBits
    let A := sturmRemainderOperands S q count ec width m n a b
    let slot := SturmRowPrefixLayout.packed q count 0
    let D := symbolicSturmDivisor r.numerator m n
    let Q := symbolicSturmQuotient p.numerator r.numerator m n
    slot.Reads q base count (A.contents input A.depth) ((⟨Q, D⟩ : SymbolicSturmRow (Coeff
      vars)).mul r) ∧
    (slot.shifted (sturmPackedRowWidth q count)).Reads q base count (A.contents input A.depth)
      (p.mul ⟨C D, D⟩) := by
  have hSource := sturmRemainderSource_reads (S := S) (q := q) (vars := vars) (base := base)
    (count := count) (sampleBits := sampleBits) (m := m) (n := n) (a := a) (b := b) (p :=
      p) (r := r)
    input ha hb bounds hCount
  exact sturmRemainderOperands_fromRaw (S := S) (q := q) (vars := vars) (base := base)
    (count := count) (sampleBits := sampleBits) (m := m) (n := n) (a := a) (b := b) (p :=
      p) (r := r)
    (Q := symbolicSturmQuotient p.numerator r.numerator m n)
    (D := symbolicSturmDivisor r.numerator m n) input hSource hN hCount

/-- This row is used when the dividend's tagged degree is at least the divisor's. -/
theorem sturmRemainderDifference_reads {S : LayerSchedule} {q vars base count sampleBits m n : ℕ}
    {a b : SturmRowPrefixLayout} {p r : SymbolicSturmRow (Coeff vars)}
    (input : Fin S.literalCount → Bool)
    (ha : a.Reads q base count (S.contents input S.depth) p)
    (hb : b.Reads q base count (S.contents input S.depth) r)
    (bounds : SturmPrefixArithmeticBounds q base count sampleBits ⟨true, m, n, 0⟩ p r)
    (hN : 1 < 2 ^ q) (hCount : count < 2 ^ q) (hn : n ≤ m) :
    let ec := base ^ vars
    let width := integerGridDeterminantWidth ec sampleBits
    let A := sturmRemainderDifference S q count ec width m n a b
    (SturmRowPrefixLayout.packed q count 0).Reads q base count (A.contents input A.depth)
      (p.remainder r m n) := by
  intro ec width A
  let operands := sturmRemainderOperands S q count ec width m n a b
  let args : Fin operands.literalCount → Bool := input
  have hOperands := sturmRemainderOperands_reads input ha hb bounds hN hCount
  have h := sturmRowDifferenceStage_reads (S := operands) args hOperands.2 hOperands.1
  change (SturmRowPrefixLayout.packed q count 0).Reads q base count (A.contents input
    A.depth) _ at h
  simpa only [SymbolicSturmRow.mul, SymbolicSturmRow.remainder, ite_eq_right (not_lt_of_ge hn),
    symbolicSturmRemainder, mul_comm p.numerator (C (symbolicSturmDivisor r.numerator m n))] using h

end RelativizedClasses
