import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.AugmentedSite.ReadLocalLayout
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.AugmentedSite.ReadNegation

/-! # Exact packed operands of the local Sturm leading test -/

namespace RelativizedClasses

open PolynomialSystems

private abbrev Coeff (vars : ℕ) := MvPolynomial (Fin vars) ℤ

/-- Both normalized rows keep their exact prefixes, with the left numerator negated. -/
theorem sturmSiteLocalRows_reads {S : LayerSchedule} {q vars base count sampleBits m n u v : ℕ}
    {a b : SturmRowPrefixLayout} {p r : SymbolicSturmRow (Coeff vars)}
    (input : Fin S.literalCount → Bool)
    (ha : a.Reads q base count (S.contents input S.depth) p)
    (hb : b.Reads q base count (S.contents input S.depth) r)
    (hu : SturmPrefixArithmeticBounds q base count sampleBits ⟨false, m, n, u⟩ p r)
    (hv : SturmPrefixArithmeticBounds q base count sampleBits ⟨false, m, n, v⟩ p r)
    (hc : count < 2 ^ q) :
    let ec := base ^ vars
    let width := integerGridDeterminantWidth ec sampleBits
    let C := sturmSiteLocalRows S q count ec width m n u v a b
    let read := C.contents input C.depth
    (SturmRowPrefixLayout.packed q count 0).Reads q base count read (p.normalizedAt r m n u).neg ∧
    (SturmRowPrefixLayout.packed q count (sturmPackedRowWidth q count)).Reads q base count read
      (p.normalizedAt r m n v) := by
  intro ec width C read
  let rowWidth := sturmPackedRowWidth q count
  let low := SturmRowPrefixLayout.packed q count 0
  let high := SturmRowPrefixLayout.packed q count rowWidth
  let U := sturmNormalizedRowStage S q count ec width m n u a b
  let V := sturmNormalizedRowStage U q count ec width m n v (a.shifted rowWidth)
    (b.shifted rowWidth)
  have hp : (a.shifted rowWidth).Reads q base count (U.contents input U.depth) p :=
    ha.shifted (sturmNormalizedRowStage_retained S q count ec width m n u a b input)
  have hr : (b.shifted rowWidth).Reads q base count (U.contents input U.depth) r :=
    hb.shifted (sturmNormalizedRowStage_retained S q count ec width m n u a b input)
  have hu₀ : low.Reads q base count (U.contents input U.depth) (p.normalizedAt r m n u) :=
    sturmNormalizedRowStage_reads input ha hb hu hc
  have hv₀ : low.Reads q base count (V.contents input V.depth) (p.normalizedAt r m n v) :=
    sturmNormalizedRowStage_reads (source := U) input hp hr hv hc
  have hLayout : low.shifted rowWidth = high := by
    simp only [low, high, SturmRowPrefixLayout.packed, SturmRowPrefixLayout.shifted,
      Nat.add_zero, Nat.zero_add]
  have hVKeep (k : ℕ) : V.contents input V.depth (rowWidth + k) = U.contents input U.depth k :=
    sturmNormalizedRowStage_retained U q count ec width m n v (a.shifted rowWidth) (b.shifted
      rowWidth) input k
  have hCKeep (k : ℕ) : read (rowWidth + k) = V.contents input V.depth k :=
    sturmSiteNegatedRow_retained V q count high input k
  have hu₁ : high.Reads q base count (V.contents input V.depth) (p.normalizedAt r m n u) := by
    rw [← hLayout]
    exact hu₀.shifted hVKeep
  have hh : high.Reads q base count read (p.normalizedAt r m n v) := by
    rw [← hLayout]
    exact hv₀.shifted hCKeep
  exact ⟨sturmSiteNegatedRow_reads (S := V) input hu₁, hh⟩

end RelativizedClasses
