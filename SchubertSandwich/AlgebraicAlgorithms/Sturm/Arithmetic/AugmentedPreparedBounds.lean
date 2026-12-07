import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.Capacity.Core

/-! # The shared arithmetic certificates for the five tagged preprocessing calls -/

namespace RelativizedClasses

open PolynomialSystems

private abbrev Coeff (vars : ℕ) := MvPolynomial (Fin vars) ℤ

/-- The same count and sample width serve every tagged operation on this chart. -/
structure SturmPreparedBounds {vars : ℕ} (q base count sampleBits : ℕ)
    (p g : SymbolicSturmRow (Coeff vars)) (t : SymbolicSturmRow.TarskiTags) : Prop where
  repeated : SturmPrefixArithmeticBounds q base count sampleBits
    ⟨false, t.rootDegree, t.derivativeDegree, t.repeatedDegree⟩ p p.derivative
  squarefree : SturmPrefixArithmeticBounds q base count sampleBits ⟨true, t.rootDegree,
    t.repeatedDegree, 0⟩
    p (p.normalizedAt p.derivative t.rootDegree t.derivativeDegree t.repeatedDegree)
  common : let sf := p.squarefree t.rootDegree t.derivativeDegree t.repeatedDegree
    SturmPrefixArithmeticBounds q base count sampleBits ⟨false, t.squarefreeDegree, t.testDegree,
      t.commonDegree⟩ sf g
  first : let sf := p.squarefree t.rootDegree t.derivativeDegree t.repeatedDegree
    SturmPrefixArithmeticBounds q base count sampleBits ⟨true, t.squarefreeDegree,
      t.commonDegree, 0⟩
      sf (sf.normalizedAt g t.squarefreeDegree t.testDegree t.commonDegree)
  second : let left := p.tarskiFirst g t
    SturmPrefixArithmeticBounds q base count sampleBits ⟨true, t.dividendDegree, t.firstDegree, 0⟩
      (left.derivative.mul g) left

/-- Instantiate all five calls at the common chart budget, for every proposed tag. -/
theorem SturmPreparedBounds.ofColumn {q base vars cap B W a : ℕ}
    (h : SturmColumnPrecisionBounds q base vars cap B W a)
    {p g : Polynomial (Coeff vars)} {t : BoundedTarskiTags cap}
    (rows : SturmColumnStages (mvTotalDegreeMeasure (Fin vars) ℤ)
      (intMagnitudeMeasure.mvCoefficients (Fin vars)) p g t B W) :
    SturmPreparedBounds q base (sturmColumnPrefixCount cap) (sturmColumnSampleBits vars cap W base)
      (SymbolicSturmRow.ofPolynomial p) (SymbolicSturmRow.ofPolynomial g) t.tags :=
  ⟨h.frame rows.parameter rows.derivative false (t.1 0) (t.1 1) (t.1 2).val,
    h.frame rows.parameter rows.repeatedFactor true (t.1 0) (t.1 2) 0,
    h.frame rows.squarefree rows.test false (t.1 3) (t.1 4) (t.1 5).val,
    h.frame rows.squarefree rows.commonFactor true (t.1 3) (t.1 5) 0,
    h.frame rows.dividend rows.first true (t.1 7) (t.1 6) 0⟩

end RelativizedClasses
