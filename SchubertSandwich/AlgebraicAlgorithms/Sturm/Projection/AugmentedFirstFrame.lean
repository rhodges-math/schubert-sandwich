import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.AugmentedArithmetic
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Symbolic.Tarski

/-! # Pack the square-free and nonzero-test numerators for an augmented chart -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev Coeff (vars : ℕ) := MvPolynomial (Fin vars) ℤ

/-- Remove repeated roots and test zeros with two tagged common-factor quotients. -/
def sturmTarskiFirstFrame (S : LayerSchedule) (q count ec width : ℕ)
    (t : SymbolicSturmRow.TarskiTags) (a derivative b : SturmRowPrefixLayout) : LayerSchedule :=
  let A := sturmRemoveCommonStage S q count ec width t.rootDegree t.derivativeDegree
    t.repeatedDegree
    a derivative
  sturmRemoveCommonStage A q count ec width t.squarefreeDegree t.testDegree t.commonDegree
    (SturmRowPrefixLayout.packed q count 0) (b.shifted (sturmPackedRowWidth q count))

/-- The frame preparing the first Tarski row from the input row, derivative and test has a
polynomial-time directory. -/
theorem sturmTarskiFirstFrame_directory {S : List Bool → LayerSchedule} (hs : LayerDirectory S)
    {q count ec width m n j u v k : List Bool → ℕ}
    (hq : UnaryFn q) (hc : DirectoryNat count) (he : DirectoryNat ec) (hw : DirectoryNat width)
    (hm : DirectoryNat m) (hn : DirectoryNat n) (hj : DirectoryNat j)
    (hu : DirectoryNat u) (hv : DirectoryNat v) (hk : DirectoryNat k)
    {a da b : List Bool → SturmRowPrefixLayout}
    (ha : SturmRowPrefixLayout.Directory a) (hd : SturmRowPrefixLayout.Directory da)
    (hb : SturmRowPrefixLayout.Directory b) :
    LayerDirectory (fun x => sturmTarskiFirstFrame (S x) (q x) (count x) (ec x) (width x)
      ⟨m x, n x, j x, u x, v x, k x, 0, 0, false⟩ (a x) (da x) (b x)) := by
  let N := DirectoryNat.twoPow hq
  let size := (hc.add (.constant 1)).mul (N.mul N)
  let sf := sturmRemoveCommonStageDirectory hs hq hc he hw hm hn hj ha hd
  exact sturmRemoveCommonStageDirectory sf hq hc he hw hu hv hk
    (SturmRowPrefixLayout.Directory.packed hq hc (.constant 0)) (hb.shifted size)

/-- The first Tarski frame preserves the original source register values in its retained suffix. -/
theorem sturmTarskiFirstFrame_retained (S : LayerSchedule) (q count ec width : ℕ)
    (t : SymbolicSturmRow.TarskiTags) (a da b : SturmRowPrefixLayout)
    (input : Fin S.literalCount → Bool) (k : ℕ) :
    let F := sturmTarskiFirstFrame S q count ec width t a da b
    let size := sturmPackedRowWidth q count
    F.contents input F.depth (size + (size + k)) = S.contents input S.depth k := by
  intro F size
  let A := sturmRemoveCommonStage S q count ec width t.rootDegree t.derivativeDegree
    t.repeatedDegree a da
  let packed := SturmRowPrefixLayout.packed q count 0
  exact (sturmRemoveCommonStage_retained A q count ec width t.squarefreeDegree t.testDegree
    t.commonDegree packed (b.shifted size) input (size + k)).trans
      (sturmRemoveCommonStage_retained S q count ec width t.rootDegree t.derivativeDegree
        t.repeatedDegree a da input k)

/-- The final numerator and denominator are those of the nonzero-test row. -/
theorem sturmTarskiFirstFrame_first {S : LayerSchedule} {q vars base count sampleBits : ℕ}
    {t : SymbolicSturmRow.TarskiTags} {a da b : SturmRowPrefixLayout}
    {p g : SymbolicSturmRow (Coeff vars)} (input : Fin S.literalCount → Bool)
    (hP : a.Reads q base count (S.contents input S.depth) p)
    (hDerivative : da.Reads q base count (S.contents input S.depth) p.derivative)
    (hG : b.Reads q base count (S.contents input S.depth) g)
    (hRepeated : SturmPrefixArithmeticBounds q base count sampleBits
      ⟨false, t.rootDegree, t.derivativeDegree, t.repeatedDegree⟩ p p.derivative)
    (hSquarefree : SturmPrefixArithmeticBounds q base count sampleBits ⟨true, t.rootDegree,
      t.repeatedDegree, 0⟩
      p (p.normalizedAt p.derivative t.rootDegree t.derivativeDegree t.repeatedDegree))
    (hCommon : let sf := p.squarefree t.rootDegree t.derivativeDegree t.repeatedDegree
      SturmPrefixArithmeticBounds q base count sampleBits ⟨false, t.squarefreeDegree, t.testDegree,
        t.commonDegree⟩
        sf g)
    (hFirst : let sf := p.squarefree t.rootDegree t.derivativeDegree t.repeatedDegree
      SturmPrefixArithmeticBounds q base count sampleBits ⟨true, t.squarefreeDegree,
        t.commonDegree, 0⟩
        sf (sf.normalizedAt g t.squarefreeDegree t.testDegree t.commonDegree))
    (hc : count < 2 ^ q) :
    let ec := base ^ vars
    let width := integerGridDeterminantWidth ec sampleBits
    let F := sturmTarskiFirstFrame S q count ec width t a da b
    (SturmRowPrefixLayout.packed q count 0).Reads q base count (F.contents input F.depth)
      (p.tarskiFirst g t) := by
  intro ec width F
  let size := sturmPackedRowWidth q count
  let A := sturmRemoveCommonStage S q count ec width t.rootDegree t.derivativeDegree
    t.repeatedDegree a da
  let packed := SturmRowPrefixLayout.packed q count 0
  let sf := p.squarefree t.rootDegree t.derivativeDegree t.repeatedDegree
  have hRow : packed.Reads q base count (A.contents input A.depth) sf :=
    sturmRemoveCommonStage_reads input hP hDerivative hRepeated hSquarefree hc
  have hKeepA := sturmRemoveCommonStage_retained S q count ec width t.rootDegree t.derivativeDegree
    t.repeatedDegree a da input
  have hTest : (b.shifted size).Reads q base count (A.contents input A.depth) g :=
    hG.shifted hKeepA
  let args : Fin A.literalCount → Bool := input
  have hResult := sturmRemoveCommonStage_reads (source := A) (q := q) (vars := vars)
    (base := base) (count := count) (sampleBits := sampleBits) (m := t.squarefreeDegree)
    (n := t.testDegree) (j := t.commonDegree) (p := sf) (r := g)
    args hRow hTest hCommon hFirst hc
  exact hResult

/-- The first removal remains in the frame as the square-free row. -/
theorem sturmTarskiFirstFrame_squarefree {S : LayerSchedule} {q vars base count sampleBits : ℕ}
    {t : SymbolicSturmRow.TarskiTags} {a da b : SturmRowPrefixLayout}
    {p : SymbolicSturmRow (Coeff vars)} (input : Fin S.literalCount → Bool)
    (hP : a.Reads q base count (S.contents input S.depth) p)
    (hDerivative : da.Reads q base count (S.contents input S.depth) p.derivative)
    (hRepeated : SturmPrefixArithmeticBounds q base count sampleBits
      ⟨false, t.rootDegree, t.derivativeDegree, t.repeatedDegree⟩ p p.derivative)
    (hSquarefree : SturmPrefixArithmeticBounds q base count sampleBits ⟨true, t.rootDegree,
      t.repeatedDegree, 0⟩
      p (p.normalizedAt p.derivative t.rootDegree t.derivativeDegree t.repeatedDegree))
    (hc : count < 2 ^ q) :
    let ec := base ^ vars
    let width := integerGridDeterminantWidth ec sampleBits
    let F := sturmTarskiFirstFrame S q count ec width t a da b
    let size := sturmPackedRowWidth q count
    ((SturmRowPrefixLayout.packed q count 0).shifted size).Reads q base count (F.contents
      input F.depth)
      (p.squarefree t.rootDegree t.derivativeDegree t.repeatedDegree) := by
  intro ec width F size
  let A := sturmRemoveCommonStage S q count ec width t.rootDegree t.derivativeDegree
    t.repeatedDegree a da
  let packed := SturmRowPrefixLayout.packed q count 0
  let sf := p.squarefree t.rootDegree t.derivativeDegree t.repeatedDegree
  have hRow : packed.Reads q base count (A.contents input A.depth) sf :=
    sturmRemoveCommonStage_reads input hP hDerivative hRepeated hSquarefree hc
  exact hRow.shifted (sturmRemoveCommonStage_retained A q count ec width t.squarefreeDegree
    t.testDegree
    t.commonDegree packed (b.shifted size) input)

end RelativizedClasses
