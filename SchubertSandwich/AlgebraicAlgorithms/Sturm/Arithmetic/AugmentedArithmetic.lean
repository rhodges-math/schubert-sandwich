import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.AugmentedQuotient

/-! # Remove a common factor from packed symbolic Sturm rows -/

namespace RelativizedClasses

open Complexity PolynomialSystems
open scoped Polynomial

private abbrev Coeff (vars : ℕ) := MvPolynomial (Fin vars) ℤ

/-- Move every address in a row by the same offset. -/
def SturmRowPrefixLayout.shifted (layout : SturmRowPrefixLayout) (offset : ℕ)
    : SturmRowPrefixLayout :=
  ⟨offset + layout.numerator, layout.stride, offset + layout.denominator⟩

/-- Adding a polynomial-time offset to the row fields preserves the compact layout directory. -/
theorem SturmRowPrefixLayout.Directory.shifted {layout : List Bool → SturmRowPrefixLayout}
    (hl : SturmRowPrefixLayout.Directory layout) {offset : List Bool → ℕ} (ho : DirectoryNat
      offset) :
    SturmRowPrefixLayout.Directory (fun x => (layout x).shifted (offset x)) :=
  ⟨ho.add hl.numerator, hl.stride, ho.add hl.denominator⟩

/-- Moving every source register by the offset preserves the row readback under the shifted
layout. -/
theorem SturmRowPrefixLayout.Reads.shifted {vars q base count offset : ℕ}
    {layout : SturmRowPrefixLayout} {old read : ℕ → Bool} {p : SymbolicSturmRow (Coeff vars)}
    (h : layout.Reads q base count old p) (hr : ∀ k, read (offset + k) = old k) :
    (layout.shifted offset).Reads q base count read p := by
  constructor
  · intro k b
    simpa only [SturmRowPrefixLayout.shifted, Nat.add_assoc] using
      (hr (layout.numerator + k.val * layout.stride + b.val)).trans (h.1 k b)
  · intro b
    simpa only [SturmRowPrefixLayout.shifted, Nat.add_assoc] using
      (hr (layout.denominator + b.val)).trans (h.2 b)

/-- Use the normalized Sylvester row as divisor at the explicitly tagged
degree, keeping the incoming registers behind the packed result. -/
def sturmRemoveCommonStage (source : LayerSchedule) (q count ec width m n j : ℕ)
    (a b : SturmRowPrefixLayout) : LayerSchedule :=
  let A := sturmNormalizedRowStage source q count ec width m n j a b
  let offset := sturmPackedRowWidth q count
  sturmQuotientRowStage A q count ec width m j
    (a.shifted offset) (SturmRowPrefixLayout.packed q count 0) offset source.width

/-- The stage that removes the common polynomial factor from a Sturm row has a polynomial-time
directory. -/
theorem sturmRemoveCommonStageDirectory {source : List Bool → LayerSchedule}
    {q count ec width m n j : List Bool → ℕ} {a b : List Bool → SturmRowPrefixLayout}
    (hs : LayerDirectory source) (hq : UnaryFn q) (hc : DirectoryNat count)
    (he : DirectoryNat ec) (hw : DirectoryNat width) (hm : DirectoryNat m)
    (hn : DirectoryNat n) (hj : DirectoryNat j)
    (ha : SturmRowPrefixLayout.Directory a) (hb : SturmRowPrefixLayout.Directory b) :
    LayerDirectory (fun x => sturmRemoveCommonStage (source x) (q x) (count x) (ec x) (width x)
      (m x) (n x) (j x) (a x) (b x)) := by
  let N := DirectoryNat.twoPow hq
  let offset := (hc.add (.constant 1)).mul (N.mul N)
  let A := sturmNormalizedRowStageDirectory hs hq hc he hw hm hn hj ha hb
  exact sturmQuotientRowStageDirectory A hq hc he hw hm hj (ha.shifted offset)
    (SturmRowPrefixLayout.Directory.packed hq hc (.constant 0)) offset hs.width

/-- The source registers appear unchanged after the packed row returned by common-factor removal. -/
theorem sturmRemoveCommonStage_retained (source : LayerSchedule) (q count ec width m n j : ℕ)
    (a b : SturmRowPrefixLayout) (input : Fin source.literalCount → Bool) (k : ℕ) :
    let S := sturmRemoveCommonStage source q count ec width m n j a b
    S.contents input S.depth (sturmPackedRowWidth q count + k) = source.contents input
      source.depth k := by
  intro S
  let A := sturmNormalizedRowStage source q count ec width m n j a b
  let offset := sturmPackedRowWidth q count
  have h := sturmQuotientRowStage_kept A q count ec width m j (a.shifted offset)
    (SturmRowPrefixLayout.packed q count 0) offset source.width input k
  change S.contents input S.depth (offset + k) =
    (if k < source.width then A.contents input A.depth (offset + k) else false) at h
  rw [h]
  by_cases hk : k < source.width
  · rw [ite_eq_left hk]
    exact sturmNormalizedRowStage_retained source q count ec width m n j a b input k
  · rw [ite_eq_right hk]
    exact (contents_zero_outside source input _ k hk).symm

/-- The Sylvester and triangular banks each have their own interpolation
certificate. Their exact output is the packed numerator and denominator of
the symbolic common-factor quotient. -/
theorem sturmRemoveCommonStage_reads {source : LayerSchedule} {q vars base count sampleBits
    m n j : ℕ}
    {a b : SturmRowPrefixLayout} {p r : SymbolicSturmRow (Coeff vars)}
    (input : Fin source.literalCount → Bool)
    (ha : a.Reads q base count (source.contents input source.depth) p)
    (hb : b.Reads q base count (source.contents input source.depth) r)
    (hNorm : SturmPrefixArithmeticBounds q base count sampleBits ⟨false, m, n, j⟩ p r)
    (hQuot : SturmPrefixArithmeticBounds q base count sampleBits ⟨true, m, j, 0⟩ p
      (p.normalizedAt r m n j))
    (hc : count < 2 ^ q) :
    let ec := base ^ vars
    let width := integerGridDeterminantWidth ec sampleBits
    let S := sturmRemoveCommonStage source q count ec width m n j a b
    (SturmRowPrefixLayout.packed q count 0).Reads q base count (S.contents input S.depth)
      (p.removeCommon r m n j) := by
  intro ec width S
  let A := sturmNormalizedRowStage source q count ec width m n j a b
  let offset := sturmPackedRowWidth q count
  have hLeft : (a.shifted offset).Reads q base count (A.contents input A.depth) p :=
    ha.shifted (sturmNormalizedRowStage_retained source q count ec width m n j a b input)
  have hRight : (SturmRowPrefixLayout.packed q count 0).Reads q base count (A.contents
    input A.depth)
      (p.normalizedAt r m n j) :=
    sturmNormalizedRowStage_reads input ha hb hNorm hc
  exact sturmQuotientRowStage_reads (source := A) (keepAt := offset) (keep := source.width)
    input hLeft hRight hQuot hc

end RelativizedClasses
