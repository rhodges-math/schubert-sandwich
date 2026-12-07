import SchubertSandwich.Paper.CompressionSlabBounds

/-! # Polynomial-time homogeneous slab fields

The integer fields are computed from the serialized matrix, existing inverse and normal
programs, bounded row maxima, and signed-word arithmetic at one polynomial width.
-/

noncomputable section

namespace Sandwich

open Complexity LinearProgramming

/-- The first maximal inverse-row sum is found by a bounded polynomial-time search. -/
theorem compressionInverseRowArgmax_unary {W Dim A : List Bool → ℕ}
    {Scale : List Bool → ℤ} {B : List Bool → ℕ → ℕ → ℤ} {X : List Bool → List Bool}
    (hW : UnaryFn W) (hd : UnaryFn Dim) (hScale : WordFn W Scale)
    (bScale : ∀ z, |Scale z| ≤ (2 : ℤ) ^ A z) (hX : X ∈ FP)
    (hrep : ∀ z, X z = matStr (W z) (B z) (Dim z) (Dim z))
    (hB : ∀ z i, i < Dim z → ∀ j, j < Dim z → |B z i j| ≤ (2 : ℤ) ^ A z)
    (hwidth : ∀ z, compressionSlabWidth (Dim z) (A z) ≤ W z) :
    UnaryFn fun z => argmaxIdx (safeInverseRowSum (B z) (Dim z) (Scale z)) (Dim z) := by
  have hbase z := (compressionSlabWidth_inverse (Dim z) (A z)).trans (hwidth z)
  have hrow := safeInverseRowSum_wordFn hW.lift hd.lift UnaryFn.index
    (hScale.comp pairFst_mem_FP) (fun y => bScale (pairFst y))
    (mem_FP_comp pairFst_mem_FP hX) (fun y => hrep (pairFst y))
    (fun y => hB (pairFst y)) (fun y => hbase (pairFst y))
  have hmax := UnaryFn.argmaxIdx (W := W) hd hrow (fun z i _ j _ => by
    apply fits_of_abs_le_two_pow (abs_sub_le_two_pow
      (safeInverseRowSum_abs_le (hB z) (Scale z) (bScale z) j)
      (safeInverseRowSum_abs_le (hB z) (Scale z) (bScale z) i))
    have hw := hwidth z
    unfold compressionSlabWidth compressionSlabMagnitude at hw
    omega)
  exact hmax

/-- The exact maximum inverse-row numerator is a uniform polynomial-time word. -/
theorem compressionInverseRowMax_wordFn {W Dim A : List Bool → ℕ}
    {Scale : List Bool → ℤ} {B : List Bool → ℕ → ℕ → ℤ} {X : List Bool → List Bool}
    (hW : UnaryFn W) (hd : UnaryFn Dim) (hScale : WordFn W Scale)
    (bScale : ∀ z, |Scale z| ≤ (2 : ℤ) ^ A z) (hX : X ∈ FP)
    (hrep : ∀ z, X z = matStr (W z) (B z) (Dim z) (Dim z))
    (hB : ∀ z i, i < Dim z → ∀ j, j < Dim z → |B z i j| ≤ (2 : ℤ) ^ A z)
    (hwidth : ∀ z, compressionSlabWidth (Dim z) (A z) ≤ W z) :
    WordFn W fun z => compressionInverseRowMax (B z) (Dim z) (Scale z) := by
  exact safeInverseRowSum_wordFn hW hd
    (compressionInverseRowArgmax_unary hW hd hScale bScale hX hrep hB hwidth)
    hScale bScale hX hrep hB
    (fun z => (compressionSlabWidth_inverse (Dim z) (A z)).trans (hwidth z))

/-- A selected homogeneous row coefficient is a uniform polynomial-time word. -/
theorem compressionSlabRow_wordFn {W Dim A Tag Row I : List Bool → ℕ}
    {Scale : List Bool → ℤ} {Negative : List Bool → Bool}
    {B : List Bool → ℕ → ℕ → ℤ} {X : List Bool → List Bool}
    (hW : UnaryFn W) (hd : UnaryFn Dim) (hTag : UnaryFn Tag) (hRow : UnaryFn Row)
    (hi : UnaryFn I) (hNegative : FPPred fun z => Negative z = true)
    (hScale : WordFn W Scale) (bScale : ∀ z, |Scale z| ≤ (2 : ℤ) ^ A z) (hX : X ∈ FP)
    (hrep : ∀ z, X z = matStr (W z) (B z) (Dim z) (Dim z))
    (hB : ∀ z i, i < Dim z → ∀ j, j < Dim z → |B z i j| ≤ (2 : ℤ) ^ A z)
    (hwidth : ∀ z, compressionSlabWidth (Dim z) (A z) ≤ W z) :
    WordFn W fun z =>
      compressionSlabRow (B z) (Dim z) (Scale z) (Tag z) (Row z) (Negative z) (I z) := by
  have hbase z := (compressionSlabWidth_inverse (Dim z) (A z)).trans (hwidth z)
  have hnormal := slabNormalNumerator_wordFn hW hd hi hScale bScale hX hrep hB hbase
  have hinverse := safeInverseNum_wordFn hW hd hRow hi hScale hX hrep hB hbase
  exact WordFn.ite (FPPred.eq hTag (UnaryFn.const 0)) (hScale.mul hnormal)
    (WordFn.ite ((FPPred.eq hTag (UnaryFn.const 1)).and hNegative) hinverse.neg hinverse)

/-- A selected normal-column action is polynomial-time, including unused-column queries. -/
theorem compressionNormalAction_wordFn {W Dim A J : List Bool → ℕ}
    {Scale : List Bool → ℤ} {B : List Bool → ℕ → ℕ → ℤ} {X : List Bool → List Bool}
    (hW : UnaryFn W) (hd : UnaryFn Dim) (hj : UnaryFn J) (hScale : WordFn W Scale)
    (bScale : ∀ z, |Scale z| ≤ (2 : ℤ) ^ A z) (hX : X ∈ FP)
    (hrep : ∀ z, X z = matStr (W z) (B z) (Dim z) (Dim z))
    (hB : ∀ z i, i < Dim z → ∀ j, j < Dim z → |B z i j| ≤ (2 : ℤ) ^ A z)
    (hwidth : ∀ z, compressionSlabWidth (Dim z) (A z) ≤ W z) :
    WordFn W fun z => compressionNormalAction (B z) (Dim z) (Scale z) (J z) := by
  have hbase z := (compressionSlabWidth_inverse (Dim z) (A z)).trans (hwidth z)
  have hnormal := slabNormalNumerator_wordFn hW.lift hd.lift UnaryFn.index
    (hScale.comp pairFst_mem_FP) (fun y => bScale (pairFst y))
    (mem_FP_comp pairFst_mem_FP hX) (fun y => hrep (pairFst y))
    (fun y => hB (pairFst y)) (fun y => hbase (pairFst y))
  have hentry := WordFn.readMat_total (mem_FP_comp pairFst_mem_FP hX) hW.lift hd.lift
    hd.lift UnaryFn.index hj.lift (fun y => hrep (pairFst y))
  have hsum := WordFn.sum (f := fun z i => slabNormalNumerator (B z) (Dim z) (Scale z) i *
    (if i < Dim z ∧ J z < Dim z then B z i (J z) else 0)) hW hd (hnormal.mul hentry)
  apply (WordFn.ite (FPPred.lt hj hd) hsum (WordFn.zero hW)).of_eq
  intro z
  unfold compressionNormalAction
  split_ifs with hz
  · apply Finset.sum_congr rfl
    intro i hi
    rw [ite_eq_left ⟨Finset.mem_range.mp hi, hz⟩]
  · rfl

/-- The cleared bad-case tolerance is a polynomial-time word computed by finite sums. -/
theorem compressionSlabBadRhs_wordFn {W Dim A : List Bool → ℕ}
    {Scale R E : List Bool → ℤ} {B : List Bool → ℕ → ℕ → ℤ} {X : List Bool → List Bool}
    (hW : UnaryFn W) (hd : UnaryFn Dim) (hScale : WordFn W Scale)
    (hR : WordFn W R) (hE : WordFn W E)
    (bScale : ∀ z, |Scale z| ≤ (2 : ℤ) ^ A z) (hX : X ∈ FP)
    (hrep : ∀ z, X z = matStr (W z) (B z) (Dim z) (Dim z))
    (hB : ∀ z i, i < Dim z → ∀ j, j < Dim z → |B z i j| ≤ (2 : ℤ) ^ A z)
    (hwidth : ∀ z, compressionSlabWidth (Dim z) (A z) ≤ W z) :
    WordFn W fun z => compressionSlabBadRhs (B z) (Dim z) (Scale z) (R z) (E z) := by
  have hbase z := (compressionSlabWidth_inverse (Dim z) (A z)).trans (hwidth z)
  have hn := slabNormalNumerator_wordFn hW.lift hd.lift UnaryFn.index
    (hScale.comp pairFst_mem_FP) (fun y => bScale (pairFst y))
    (mem_FP_comp pairFst_mem_FP hX) (fun y => hrep (pairFst y))
    (fun y => hB (pairFst y)) (fun y => hbase (pairFst y))
  have hnabs := hn.abs (fun y => slabNormalNumerator_fits (hB (pairFst y))
    (Scale (pairFst y)) (bScale (pairFst y)) (hbase (pairFst y)) (pairSnd y).length)
  have hnorm := WordFn.sum (f := fun z i => |slabNormalNumerator (B z) (Dim z) (Scale z) i|)
    hW hd hnabs
  have haction := compressionNormalAction_wordFn hW.lift hd.lift UnaryFn.index
    (hScale.comp pairFst_mem_FP) (fun y => bScale (pairFst y))
    (mem_FP_comp pairFst_mem_FP hX) (fun y => hrep (pairFst y))
    (fun y => hB (pairFst y)) (fun y => hwidth (pairFst y))
  have hactionabs := haction.abs (fun y => compressionSlab_fits
    (compressionNormalAction_abs_le (hB (pairFst y)) (bScale (pairFst y)) (pairSnd y).length)
    (hwidth (pairFst y)))
  have hactionnorm := WordFn.sum
    (f := fun z j => |compressionNormalAction (B z) (Dim z) (Scale z) j|)
    hW hd hactionabs
  exact (hR.mul hactionnorm).add ((hE.mul hScale).mul hnorm)

/-- The selected upper endpoint is a polynomial-time signed word. -/
theorem compressionSlabUpper_wordFn {W Dim A Tag : List Bool → ℕ}
    {Scale R E : List Bool → ℤ} {B : List Bool → ℕ → ℕ → ℤ} {X : List Bool → List Bool}
    (hW : UnaryFn W) (hd : UnaryFn Dim) (hTag : UnaryFn Tag) (hScale : WordFn W Scale)
    (hR : WordFn W R) (hE : WordFn W E)
    (bScale : ∀ z, |Scale z| ≤ (2 : ℤ) ^ A z) (hX : X ∈ FP)
    (hrep : ∀ z, X z = matStr (W z) (B z) (Dim z) (Dim z))
    (hB : ∀ z i, i < Dim z → ∀ j, j < Dim z → |B z i j| ≤ (2 : ℤ) ^ A z)
    (hwidth : ∀ z, compressionSlabWidth (Dim z) (A z) ≤ W z) :
    WordFn W fun z => compressionSlabUpper (B z) (Dim z) (Scale z) (R z) (E z) (Tag z) := by
  have hbase z := (compressionSlabWidth_inverse (Dim z) (A z)).trans (hwidth z)
  have hden := safeInverseDen_wordFn hW hd hX hrep hB hbase
  have hmax := compressionInverseRowMax_wordFn hW hd hScale bScale hX hrep hB hwidth
  have hbad := compressionSlabBadRhs_wordFn hW hd hScale hR hE bScale hX hrep hB hwidth
  exact WordFn.ite (FPPred.eq hTag (UnaryFn.const 0)) hbad
    ((hden.mul hR).add (hmax.mul hE))

/-- The selected lower endpoint is a polynomial-time signed word. -/
theorem compressionSlabLower_wordFn {W Dim A Tag : List Bool → ℕ}
    {Scale R E : List Bool → ℤ} {B : List Bool → ℕ → ℕ → ℤ} {X : List Bool → List Bool}
    (hW : UnaryFn W) (hd : UnaryFn Dim) (hTag : UnaryFn Tag) (hScale : WordFn W Scale)
    (hR : WordFn W R) (hE : WordFn W E)
    (bScale : ∀ z, |Scale z| ≤ (2 : ℤ) ^ A z) (hX : X ∈ FP)
    (hrep : ∀ z, X z = matStr (W z) (B z) (Dim z) (Dim z))
    (hB : ∀ z i, i < Dim z → ∀ j, j < Dim z → |B z i j| ≤ (2 : ℤ) ^ A z)
    (hwidth : ∀ z, compressionSlabWidth (Dim z) (A z) ≤ W z) :
    WordFn W fun z => compressionSlabLower (B z) (Dim z) (Scale z) (R z) (E z) (Tag z) := by
  have hbase z := (compressionSlabWidth_inverse (Dim z) (A z)).trans (hwidth z)
  have hden := safeInverseDen_wordFn hW hd hX hrep hB hbase
  have hmax := compressionInverseRowMax_wordFn hW hd hScale bScale hX hrep hB hwidth
  have hbad := compressionSlabBadRhs_wordFn hW hd hScale hR hE bScale hX hrep hB hwidth
  exact WordFn.ite (FPPred.eq hTag (UnaryFn.const 0)) hbad.neg
    (WordFn.ite (FPPred.eq hTag (UnaryFn.const 1))
      ((hden.mul hR).sub (((WordFn.const hW 2).mul hmax).mul hE))
      ((hden.mul hR).add (hmax.mul hE)).neg)

/-- The common ambient integer radius is computed by ordinary signed-word arithmetic. -/
theorem compressionSlabRadius_wordFn {W : List Bool → ℕ} {K R : List Bool → ℤ}
    (hW : UnaryFn W) (hK : WordFn W K) (hR : WordFn W R) :
    WordFn W fun z => compressionSlabRadius (K z) (R z) :=
  ((WordFn.const hW 2).mul (hK.add (WordFn.const hW 1))).mul hR

/-- The bad/small/large tag is computed by the existing Good test and one cleared comparison. -/
theorem compressionSlabCase_unary {W Dim A : List Bool → ℕ}
    {Scale R Budget : List Bool → ℤ} {B : List Bool → ℕ → ℕ → ℤ} {X : List Bool → List Bool}
    (hW : UnaryFn W) (hd : UnaryFn Dim) (hScale : WordFn W Scale)
    (hR : WordFn W R) (hBudget : WordFn W Budget)
    (bScale : ∀ z, |Scale z| ≤ (2 : ℤ) ^ A z)
    (bR : ∀ z, |R z| ≤ (2 : ℤ) ^ A z) (bBudget : ∀ z, |Budget z| ≤ (2 : ℤ) ^ A z)
    (hX : X ∈ FP) (hrep : ∀ z, X z = matStr (W z) (B z) (Dim z) (Dim z))
    (hB : ∀ z i, i < Dim z → ∀ j, j < Dim z → |B z i j| ≤ (2 : ℤ) ^ A z)
    (hwidth : ∀ z, compressionSlabWidth (Dim z) (A z) ≤ W z) :
    UnaryFn fun z => compressionSlabCase (B z) (Dim z) (Scale z) (R z) (Budget z) := by
  classical
  have hbase z := (compressionSlabWidth_inverse (Dim z) (A z)).trans (hwidth z)
  have hgood := inverseGoodTest_fpPred (R := A) (E := A) (Z := A)
    hW hd hScale hBudget hScale bScale bBudget bScale hX hrep hB
    (fun z => (compressionSlabWidth_tests (Dim z) (A z)).trans (hwidth z))
  have hmax := compressionInverseRowMax_wordFn hW hd hScale bScale hX hrep hB hwidth
  have hden := safeInverseDen_wordFn hW hd hX hrep hB hbase
  have hleft := (hmax.mul hmax).mul ((WordFn.const hW 2).mul hR)
  have hright := (hden.mul hden).mul hScale
  have hcompare := FPPred.le_of_wordFn hleft hright (fun z => by
    simpa only [pow_two] using compressionSlab_fits
      (compressionSlabCaseDifference_abs_le (hB z) (bScale z) (bR z)) (hwidth z))
  exact (UnaryFn.ite hgood (UnaryFn.ite hcompare (UnaryFn.const 1) (UnaryFn.const 2))
    (UnaryFn.const 0)).of_eq fun _ => by simp only [compressionSlabCase, pow_two]

/-- The least absolute-maximal homogeneous pivot is a bounded polynomial-time search. -/
theorem compressionSlabPivot_unary {W Dim A Tag Row : List Bool → ℕ}
    {Scale : List Bool → ℤ} {Negative : List Bool → Bool}
    {B : List Bool → ℕ → ℕ → ℤ} {X : List Bool → List Bool}
    (hW : UnaryFn W) (hd : UnaryFn Dim) (hTag : UnaryFn Tag) (hRow : UnaryFn Row)
    (hNegative : FPPred fun z => Negative z = true)
    (hScale : WordFn W Scale) (bScale : ∀ z, |Scale z| ≤ (2 : ℤ) ^ A z) (hX : X ∈ FP)
    (hrep : ∀ z, X z = matStr (W z) (B z) (Dim z) (Dim z))
    (hB : ∀ z i, i < Dim z → ∀ j, j < Dim z → |B z i j| ≤ (2 : ℤ) ^ A z)
    (hwidth : ∀ z, compressionSlabWidth (Dim z) (A z) ≤ W z) :
    UnaryFn fun z => compressionSlabPivot (B z) (Dim z) (Scale z) (Tag z) (Row z) (Negative z) := by
  have hrow := compressionSlabRow_wordFn hW.lift hd.lift hTag.lift hRow.lift UnaryFn.index
    (hNegative.comp pairFst_mem_FP) (hScale.comp pairFst_mem_FP)
    (fun y => bScale (pairFst y)) (mem_FP_comp pairFst_mem_FP hX)
    (fun y => hrep (pairFst y)) (fun y => hB (pairFst y)) (fun y => hwidth (pairFst y))
  have habs := hrow.abs (fun y => compressionSlab_fits
    (compressionSlabRow_abs_le (hB (pairFst y)) (bScale (pairFst y))
      (Tag (pairFst y)) (Row (pairFst y)) (Negative (pairFst y)) (pairSnd y).length)
    (hwidth (pairFst y)))
  exact UnaryFn.argmaxIdx (W := W) hd habs (fun z i _ j _ => by
    apply fits_of_abs_le_two_pow
    · exact abs_sub_le_two_pow
        (by simpa only [abs_abs] using
          compressionSlabRow_abs_le (hB z) (bScale z) (Tag z) (Row z) (Negative z) j)
        (by simpa only [abs_abs] using
          compressionSlabRow_abs_le (hB z) (bScale z) (Tag z) (Row z) (Negative z) i)
    · have hw := hwidth z
      unfold compressionSlabWidth at hw
      omega)

end Sandwich
