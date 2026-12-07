import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.AugmentedFirstFrame
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.DerivRows.Times
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.AugmentedRem.Guard
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.AugmentedSite.ReadLocalLayout

/-! # Collect the parameter, test and all intermediate Tarski rows -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private theorem sturmPreparedDerivative_literalCount (S : LayerSchedule) (q count : ℕ)
    (a : SturmRowPrefixLayout) :
    (sturmDerivativeRowStage S q count a).literalCount = S.literalCount := rfl

private theorem sturmPreparedFirst_literalCount (S : LayerSchedule) (q count ec width : ℕ)
    (t : SymbolicSturmRow.TarskiTags) (a derivative b : SturmRowPrefixLayout) :
    (sturmTarskiFirstFrame S q count ec width t a derivative b).literalCount = S.literalCount := rfl

private theorem sturmPreparedDividend_literalCount (S : LayerSchedule) (q count : ℕ)
    (a b : SturmRowPrefixLayout) :
    (sturmDerivativeTimesRowStage S q count a b).literalCount = S.literalCount := rfl

private theorem sturmPreparedGuard_literalCount (S : LayerSchedule) (q count ec width m n : ℕ)
    (zeroDividend : Bool) (a b : SturmRowPrefixLayout) :
    (sturmGuardedRemainderStage S q count ec width m n zeroDividend a b).literalCount
      = S.literalCount := rfl

/-- Keep each packed intermediate row for the coefficient projections at this tag. -/
def sturmPreparedRowsStage (S : LayerSchedule) (q count ec width : ℕ)
    (t : SymbolicSturmRow.TarskiTags) (a b : SturmRowPrefixLayout) : LayerSchedule :=
  let size := sturmPackedRowWidth q count
  let slot := SturmRowPrefixLayout.packed q count 0
  let D := sturmDerivativeRowStage S q count a
  let F := sturmTarskiFirstFrame D q count ec width t (a.shifted size) slot (b.shifted size)
  let U := sturmDerivativeTimesRowStage F q count slot (b.shifted (size + (size + size)))
  let T := sturmGuardedRemainderStage U q count ec width t.dividendDegree t.firstDegree
    t.dividendZero slot
    (slot.shifted (size + size))
  let hT := sturmPreparedGuard_literalCount U q count ec width t.dividendDegree t.firstDegree
    t.dividendZero
    slot (slot.shifted (size + size))
  let hU := sturmPreparedDividend_literalCount F q count slot (b.shifted (size + (size + size)))
  let hF := sturmPreparedFirst_literalCount D q count ec width t (a.shifted size) slot
    (b.shifted size)
  let hD := sturmPreparedDerivative_literalCount S q count a
  T.withInputCount S.literalCount (hT.trans (hU.trans (hF.trans hD)))

private theorem prepared_withInputCount_literalCount (R : LayerSchedule) (n : ℕ)
    (h : R.literalCount = n) : (R.withInputCount n h).literalCount = n := rfl

/-- The prepared row schedule takes exactly the original literals. -/
theorem sturmPreparedRowsStage_literalCount (S : LayerSchedule) (q count ec width : ℕ)
    (t : SymbolicSturmRow.TarskiTags) (a b : SturmRowPrefixLayout) :
    (sturmPreparedRowsStage S q count ec width t a b).literalCount = S.literalCount := by
  unfold sturmPreparedRowsStage
  apply prepared_withInputCount_literalCount

/-- The fixed-input declaration uses the same guarded remainder schedule. -/
theorem sturmPreparedRowsStage_eq_guard (S : LayerSchedule) (q count ec width : ℕ)
    (t : SymbolicSturmRow.TarskiTags) (a b : SturmRowPrefixLayout) :
    let size := sturmPackedRowWidth q count
    let slot := SturmRowPrefixLayout.packed q count 0
    let D := sturmDerivativeRowStage S q count a
    let F := sturmTarskiFirstFrame D q count ec width t (a.shifted size) slot (b.shifted size)
    let U := sturmDerivativeTimesRowStage F q count slot (b.shifted (size + (size + size)))
    sturmPreparedRowsStage S q count ec width t a b =
      sturmGuardedRemainderStage U q count ec width t.dividendDegree t.firstDegree t.dividendZero
        slot (slot.shifted (size + size)) := by
  intro size slot D F U
  unfold sturmPreparedRowsStage
  apply LayerSchedule.withInputCount_eq

/-- These offsets follow the order in which the stages prepend their rows.
The second row is first and the original parameter and test packets are last. -/
def sturmPreparedRowLayout (q count : ℕ) (a b : SturmRowPrefixLayout) (slot : Fin 7) :
    SturmRowPrefixLayout :=
  let size := sturmPackedRowWidth q count
  (![a.shifted (6 * size), SturmRowPrefixLayout.packed q count (5 * size), b.shifted (6 * size),
    SturmRowPrefixLayout.packed q count (4 * size), SturmRowPrefixLayout.packed q count (3 * size),
    SturmRowPrefixLayout.packed q count size, SturmRowPrefixLayout.packed q count 0] :
      Fin 7 → SturmRowPrefixLayout) slot

/-- The compact directory uses only the proposed degrees and the source locations of the two
inputs. -/
theorem sturmPreparedRowsStage_directory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {q count ec width m n j u v k first dividend : List Bool → ℕ}
    {zeroDividend : List Bool → Bool} {a b : List Bool → SturmRowPrefixLayout}
    (hq : UnaryFn q) (hc : DirectoryNat count) (he : DirectoryNat ec) (hw : DirectoryNat width)
    (hm : DirectoryNat m) (hn : DirectoryNat n) (hj : DirectoryNat j)
    (hu : DirectoryNat u) (hv : DirectoryNat v) (hk : DirectoryNat k)
    (hf : DirectoryNat first) (hd : DirectoryNat dividend) (hz : FPPred (fun x => zeroDividend x
      = true))
    (ha : SturmRowPrefixLayout.Directory a) (hb : SturmRowPrefixLayout.Directory b) :
    LayerDirectory (fun x => sturmPreparedRowsStage (S x) (q x) (count x) (ec x) (width x)
      ⟨m x, n x, j x, u x, v x, k x, first x, dividend x, zeroDividend x⟩ (a x) (b x)) := by
  let N := DirectoryNat.twoPow hq
  let size := (hc.add (.constant 1)).mul (N.mul N)
  let slot := SturmRowPrefixLayout.Directory.packed hq hc (.constant 0)
  let D := sturmDerivativeRowStage_directory hS hq hc ha
  let F := sturmTarskiFirstFrame_directory D hq hc he hw hm hn hj hu hv hk (ha.shifted size) slot
    (hb.shifted size)
  let U := sturmDerivativeTimesRowStage_directory F hq hc slot (hb.shifted (size.add
    (size.add size)))
  have actual := sturmGuardedRemainderStage_directory U hq hc he hw hd hf hz slot (slot.shifted
    (size.add size))
  exact actual.withInputCount (fun x => (S x).literalCount) (fun x =>
    (sturmPreparedGuard_literalCount _ _ _ _ _ _ _ _ _ _).trans
      ((sturmPreparedDividend_literalCount _ _ _ _ _).trans
        ((sturmPreparedFirst_literalCount _ _ _ _ _ _ _ _ _).trans
          (sturmPreparedDerivative_literalCount (S x) (q x) (count x) (a x)))))

end RelativizedClasses
