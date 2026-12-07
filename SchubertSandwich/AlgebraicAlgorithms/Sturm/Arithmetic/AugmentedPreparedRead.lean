import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.AugmentedPreparedRows
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.AugmentedPreparedBounds
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.AugmentedRem.Products
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.AugmentedRem.SelectRead

/-! # Read all seven prepared rows at the stored addresses -/

namespace RelativizedClasses

open PolynomialSystems

private abbrev Coeff (vars : ℕ) := MvPolynomial (Fin vars) ℤ

/-- Select one of the seven prepared rows for a Tarski query, including the input polynomials,
derivative and squarefree row. -/
noncomputable def sturmPreparedRowValue {R : Type*} [CommRing R]
    (p g : SymbolicSturmRow R) (t : SymbolicSturmRow.TarskiTags) (j : Fin 7) : SymbolicSturmRow R :=
  let first := p.tarskiFirst g t
  (![p, p.derivative, g, p.squarefree t.rootDegree t.derivativeDegree t.repeatedDegree,
    first, first.derivative.mul g, p.tarskiSecond g t] : Fin 7 → SymbolicSturmRow R) j

private theorem shifted_packed (q count offset k : ℕ) :
    (SturmRowPrefixLayout.packed q count offset).shifted k =
      SturmRowPrefixLayout.packed q count (k + offset) := by
  simp only [SturmRowPrefixLayout.shifted, SturmRowPrefixLayout.packed, Nat.add_assoc]

private theorem sturmPreparedRow_fromStages {q vars base count : ℕ} {a b : SturmRowPrefixLayout}
    {p g : SymbolicSturmRow (Coeff vars)} (t : SymbolicSturmRow.TarskiTags)
    {sourceRead derivativeRead firstRead dividendRead read : ℕ → Bool}
    (hp : a.Reads q base count sourceRead p) (hg : b.Reads q base count sourceRead g)
    (hDerivative : (SturmRowPrefixLayout.packed q count 0).Reads q base count derivativeRead
      p.derivative)
    (hSquarefree : ((SturmRowPrefixLayout.packed q count 0).shifted (sturmPackedRowWidth q
      count)).Reads
      q base count firstRead (p.squarefree t.rootDegree t.derivativeDegree t.repeatedDegree))
    (hFirst : (SturmRowPrefixLayout.packed q count 0).Reads q base count firstRead
      (p.tarskiFirst g t))
    (hDividend : (SturmRowPrefixLayout.packed q count 0).Reads q base count dividendRead
      ((p.tarskiFirst g t).derivative.mul g))
    (hSecond : (SturmRowPrefixLayout.packed q count 0).Reads q base count read (p.tarskiSecond g t))
    (hFinalS : ∀ k, read (6 * sturmPackedRowWidth q count + k) = sourceRead k)
    (hFinalD : ∀ k, read (5 * sturmPackedRowWidth q count + k) = derivativeRead k)
    (hFinalF : ∀ k, read (3 * sturmPackedRowWidth q count + k) = firstRead k)
    (hFinalU : ∀ k, read (sturmPackedRowWidth q count + k) = dividendRead k)
    (j : Fin 7) :
    (sturmPreparedRowLayout q count a b j).Reads q base count read (sturmPreparedRowValue p
      g t j) := by
  let size := sturmPackedRowWidth q count
  fin_cases j
  · exact hp.shifted hFinalS
  · change (SturmRowPrefixLayout.packed q count (5 * size)).Reads q base count read p.derivative
    simpa only [shifted_packed, Nat.add_zero] using hDerivative.shifted hFinalD
  · exact hg.shifted hFinalS
  · change (SturmRowPrefixLayout.packed q count (4 * size)).Reads q base count read
      (p.squarefree t.rootDegree t.derivativeDegree t.repeatedDegree)
    have hOffset : 3 * sturmPackedRowWidth q count + sturmPackedRowWidth q count =
        4 * sturmPackedRowWidth q count := by omega
    simpa only [shifted_packed, Nat.add_zero, hOffset] using hSquarefree.shifted hFinalF
  · change (SturmRowPrefixLayout.packed q count (3 * size)).Reads q base count read
      (p.tarskiFirst g t)
    simpa only [shifted_packed, Nat.add_zero] using hFirst.shifted hFinalF
  · change (SturmRowPrefixLayout.packed q count size).Reads q base count read ((p.tarskiFirst g
      t).derivative.mul g)
    simpa only [shifted_packed, Nat.add_zero] using hDividend.shifted hFinalU
  · exact hSecond

/-- Every intermediate numerator and common denominator is the specified symbolic row. -/
theorem sturmPreparedRowsStage_reads {S : LayerSchedule} {q vars base count sampleBits : ℕ}
    {t : SymbolicSturmRow.TarskiTags} {a b : SturmRowPrefixLayout} {p g : SymbolicSturmRow
      (Coeff vars)}
    (input : Fin S.literalCount → Bool)
    (hp : a.Reads q base count (S.contents input S.depth) p)
    (hg : b.Reads q base count (S.contents input S.depth) g)
    (bounds : SturmPreparedBounds q base count sampleBits p g t)
    (hN : 1 < 2 ^ q) (hCount : count < 2 ^ q) (j : Fin 7) :
    let ec := base ^ vars
    let width := integerGridDeterminantWidth ec sampleBits
    let T := sturmPreparedRowsStage S q count ec width t a b
    (sturmPreparedRowLayout q count a b j).Reads q base count
      (T.contents (fun i => S.contents input 0 i.val) T.depth)
      (sturmPreparedRowValue p g t j) := by
  intro ec width T
  let size := sturmPackedRowWidth q count
  let slot := SturmRowPrefixLayout.packed q count 0
  let D := sturmDerivativeRowStage S q count a
  let F := sturmTarskiFirstFrame D q count ec width t (a.shifted size) slot (b.shifted size)
  let G := b.shifted (size + (size + size))
  let U := sturmDerivativeTimesRowStage F q count slot G
  let rhs := slot.shifted (size + size)
  let V := sturmGuardedRemainderStage U q count ec width t.dividendDegree t.firstDegree
    t.dividendZero slot rhs
  let inputS : Fin S.literalCount → Bool := fun i => S.contents input 0 i.val
  let inputD : Fin D.literalCount → Bool := fun i => S.contents input 0 i.val
  let inputF : Fin F.literalCount → Bool := fun i => S.contents input 0 i.val
  let inputU : Fin U.literalCount → Bool := fun i => S.contents input 0 i.val
  let readD := D.contents inputD D.depth
  let readF := F.contents inputF F.depth
  let readU := U.contents inputU U.depth
  let readV := V.contents (fun i => S.contents input 0 i.val) V.depth
  let first := p.tarskiFirst g t
  let dividend := first.derivative.mul g
  have hInput : inputS = input := by
    funext i
    rw [show inputS i = S.contents input 0 i.val from rfl, LayerSchedule.contents,
      dite_eq_left i.isLt]
  have hpS : a.Reads q base count (S.contents inputS S.depth) p := hInput.symm ▸ hp
  have hD (k : ℕ) : readD (size + k) = S.contents input S.depth k :=
    (sturmDerivativeRowStage_retained S q count a inputS k).trans
      (congrArg (fun bits => S.contents bits S.depth k) hInput)
  have hpD : (a.shifted size).Reads q base count readD p := hp.shifted hD
  have hgD : (b.shifted size).Reads q base count readD g := hg.shifted hD
  have hDerivative : slot.Reads q base count readD p.derivative :=
    sturmDerivativeRowStage_reads inputS hpS bounds.repeated.left_degree
  have hF := sturmTarskiFirstFrame_retained D q count ec width t (a.shifted size) slot
    (b.shifted size) inputD
  have hFirst : slot.Reads q base count readF first :=
    sturmTarskiFirstFrame_first (S := D) inputD hpD hDerivative hgD bounds.repeated
      bounds.squarefree
      bounds.common bounds.first hCount
  have hSquarefree : (slot.shifted size).Reads q base count readF
      (p.squarefree t.rootDegree t.derivativeDegree t.repeatedDegree) :=
    sturmTarskiFirstFrame_squarefree (S := D) inputD hpD hDerivative bounds.repeated
      bounds.squarefree hCount
  have hgF : G.Reads q base count readF g := by
    apply hg.shifted
    intro k
    rw [show size + (size + size) + k = size + (size + (size + k)) by omega]
    exact (hF (size + k)).trans (hD k)
  have hU := sturmDerivativeTimesRowStage_retained F q count slot G inputF
  have hDividend : slot.Reads q base count readU dividend :=
    sturmDerivativeTimesRowStage_reads (source := F) inputF hN hCount hFirst hgF
      bounds.second.right_degree
  have hFirstU : rhs.Reads q base count readU first :=
    hFirst.shifted (fun k => by rw [Nat.add_assoc]; exact hU k)
  have hR := sturmGuardedRemainderStage_retained U q count ec width t.dividendDegree t.firstDegree
    t.dividendZero slot rhs inputU
  have hSecond : slot.Reads q base count readV (p.tarskiSecond g t) :=
    sturmGuardedRemainderStage_reads (S := U) (ec := ec) (width := width) t.dividendZero inputU
      hDividend (fun hn =>
      sturmRemainderDifference_reads (S := U) inputU hDividend hFirstU bounds.second hN hCount hn)
  have hFinalF (k : ℕ) : readV (3 * size + k) = readF k := by
    rw [show 3 * size + k = size + (size + (size + k)) by omega]
    exact (hR (size + (size + k))).trans (hU k)
  have hFinalD (k : ℕ) : readV (5 * size + k) = readD k := by
    rw [show 5 * size + k = 3 * size + (size + (size + k)) by omega, hFinalF]
    exact hF k
  have hFinalS (k : ℕ) : readV (6 * size + k) = S.contents input S.depth k := by
    rw [show 6 * size + k = 5 * size + (size + k) by omega, hFinalD]
    exact hD k
  have hResult := sturmPreparedRow_fromStages t hp hg hDerivative hSquarefree hFirst
    hDividend hSecond
    hFinalS hFinalD hFinalF hR j
  have hShape := sturmPreparedRowsStage_eq_guard S q count ec width t a b
  dsimp only at hShape
  have hFinal := congrArg (fun K : LayerSchedule => K.contents (fun i => S.contents input 0
    i.val) K.depth) hShape
  dsimp only [T]
  rw [hFinal]
  exact hResult

end RelativizedClasses
