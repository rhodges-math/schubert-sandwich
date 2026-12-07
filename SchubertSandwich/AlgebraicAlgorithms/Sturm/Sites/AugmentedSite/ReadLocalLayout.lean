import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.AugmentedArithmetic
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.AugmentedSite.ReadNegationLayout
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.AugmentedSite.ReadScaled
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.AugmentedSite.ReadCoefficient

/-! # The two normalized operands and the cleared local leading test -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- The leading packets represent the negative row at `u` and the row at `v`. -/
abbrev sturmSiteLocalRows (S : LayerSchedule) (q count ec width m n u v : ℕ)
    (a b : SturmRowPrefixLayout) : LayerSchedule :=
  let rowWidth := sturmPackedRowWidth q count
  let U := sturmNormalizedRowStage S q count ec width m n u a b
  let V := sturmNormalizedRowStage U q count ec width m n v (a.shifted rowWidth)
    (b.shifted rowWidth)
  sturmSiteNegatedRow V q count (SturmRowPrefixLayout.packed q count rowWidth)

/-- The schedule that prepares the two local Sturm rows has a polynomial-time directory. -/
theorem sturmSiteLocalRows_directory {S : List Bool → LayerSchedule}
    {q count ec width m n u v : List Bool → ℕ} {a b : List Bool → SturmRowPrefixLayout}
    (hS : LayerDirectory S) (hq : UnaryFn q) (hc : DirectoryNat count) (he : DirectoryNat ec)
    (hw : DirectoryNat width) (hm : DirectoryNat m) (hn : DirectoryNat n)
    (hu : DirectoryNat u) (hv : DirectoryNat v)
    (ha : SturmRowPrefixLayout.Directory a) (hb : SturmRowPrefixLayout.Directory b) :
    LayerDirectory (fun x => sturmSiteLocalRows (S x) (q x) (count x) (ec x) (width x)
      (m x) (n x) (u x) (v x) (a x) (b x)) := by
  let N := DirectoryNat.twoPow hq
  let stride := (hc.add (.constant 1)).mul (N.mul N)
  let U := sturmNormalizedRowStageDirectory hS hq hc he hw hm hn hu ha hb
  let V := sturmNormalizedRowStageDirectory U hq hc he hw hm hn hv (ha.shifted stride)
    (hb.shifted stride)
  exact sturmSiteNegatedRow_directory V hq hc (SturmRowPrefixLayout.Directory.packed hq hc stride)

/-- Expose the common input length of a schedule picked by a numeric branch. -/
def LayerSchedule.withInputCount (S : LayerSchedule) (count : ℕ)
    (h : S.literalCount = count) : LayerSchedule :=
  { S with literalCount := count, literalCount_le := h ▸ S.literalCount_le }

/-- Replacing the literal count by an equal number leaves the schedule equal to the original. -/
theorem LayerSchedule.withInputCount_eq (S : LayerSchedule) (count : ℕ)
    (h : S.literalCount = count) : S.withInputCount count h = S := by
  subst count
  cases S
  rfl

/-- A polynomial-time schedule directory survives a change to an equal literal count. -/
theorem LayerDirectory.withInputCount {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    (count : List Bool → ℕ) (h : ∀ x, (S x).literalCount = count x) :
    LayerDirectory (fun x => (S x).withInputCount (count x) (h x)) := by
  have hEq : (fun x => (S x).withInputCount (count x) (h x)) = S :=
    funext fun x => LayerSchedule.withInputCount_eq (S x) (count x) (h x)
  rw [hEq]
  exact hS

/-- Descending degree tags use the cleared remainder. Ascending tags read the left coefficient
directly. -/
abbrev sturmSiteLocalSchedule (S : LayerSchedule) (q count ec width m n u v w : ℕ)
    (a b : SturmRowPrefixLayout) : LayerSchedule :=
  let C := sturmSiteLocalRows S q count ec width m n u v a b
  let left := SturmRowPrefixLayout.packed q count 0
  let right := SturmRowPrefixLayout.packed q count (sturmPackedRowWidth q count)
  let scaled := sturmSiteScaledRemainder C q count ec width u v w left right
  let direct := sturmSiteCoefficientSign C q w left
  (if v ≤ u then scaled else direct).withInputCount S.literalCount (by split <;> rfl)

private theorem sturmSiteDirectory_ite {s t : List Bool → LayerSchedule}
    {p : List Bool → Prop} [DecidablePred p] (hp : FPPred p)
    (hs : LayerDirectory s) (ht : LayerDirectory t) :
    LayerDirectory (fun x => if p x then s x else t x) := by
  have field (f : LayerSchedule → ℕ) (hS : DirectoryNat (fun x => f (s x)))
      (hT : DirectoryNat (fun x => f (t x))) : DirectoryNat (fun x => f (if p x then s x
        else t x)) :=
    (mem_FP_of_eq (FPPred.ite_mem_FP hp hS hT) fun x => by by_cases h : p x <;> simp [h])
  refine ⟨field _ hs.literalCount ht.literalCount, field _ hs.resultCount ht.resultCount,
    field _ hs.depth ht.depth, field _ hs.width ht.width, ?_⟩
  intro shape layer wire hf hl hw
  exact (DirectoryGate.branch (hp.comp hf) (hs.router hf hl hw) (ht.router hf hl hw)).equal
    (fun x => by by_cases h : p (shape x) <;> simp [h])

/-- The local schedule has a polynomial-time directory for both the scaled remainder and coefficient
tests. -/
theorem sturmSiteLocalSchedule_directory {S : List Bool → LayerSchedule}
    {q count ec width m n u v w : List Bool → ℕ} {a b : List Bool → SturmRowPrefixLayout}
    (hS : LayerDirectory S) (hq : UnaryFn q) (hc : DirectoryNat count) (he : DirectoryNat ec)
    (hw : DirectoryNat width) (hm : DirectoryNat m) (hn : DirectoryNat n)
    (hu : DirectoryNat u) (hv : DirectoryNat v) (hi : DirectoryNat w)
    (ha : SturmRowPrefixLayout.Directory a) (hb : SturmRowPrefixLayout.Directory b) :
    LayerDirectory (fun x => sturmSiteLocalSchedule (S x) (q x) (count x) (ec x) (width x)
      (m x) (n x) (u x) (v x) (w x) (a x) (b x)) := by
  let N := DirectoryNat.twoPow hq
  let stride := (hc.add (.constant 1)).mul (N.mul N)
  let H := sturmSiteLocalRows_directory hS hq hc he hw hm hn hu hv ha hb
  let left := SturmRowPrefixLayout.Directory.packed hq hc (.constant 0)
  let right := SturmRowPrefixLayout.Directory.packed hq hc stride
  let branch := sturmSiteDirectory_ite (hv.le hu)
    (sturmSiteScaledRemainder_directory H hq hc he hw hu hv hi left right)
    (sturmSiteCoefficientSign_directory H hq hi left)
  exact branch.withInputCount (fun x => (S x).literalCount) (fun x => by split <;> rfl)

end RelativizedClasses
