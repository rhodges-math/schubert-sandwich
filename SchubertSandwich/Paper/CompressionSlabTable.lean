import SchubertSandwich.Paper.CompressionSlabFP

/-! # Serialization of the ordered integer slab list -/

noncomputable section

namespace Sandwich

open Complexity LinearProgramming

/-- The case determines how many rows are listed. -/
def compressionSlabCount (d tag : ℕ) : ℕ := if tag = 1 then 2 * d else 1

/-- The slot selects a row in the signed list, or the sole row of another case. -/
def compressionSlabRowNumber (B : ℕ → ℕ → ℤ) (d : ℕ) (D : ℤ) (tag slot : ℕ) : ℕ :=
  if tag = 1 then slot / 2 else if tag = 2 then argmaxIdx (safeInverseRowSum B d D) d else 0

/-- A signed list takes its negative rows at the odd slots. -/
def compressionSlabNegative (tag slot : ℕ) : Bool := decide (tag = 1 ∧ slot % 2 = 1)

/-- The lower bound, upper bound and integer row of one inequality. -/
def compressionSlabTableEntry (B : ℕ → ℕ → ℤ) (d W tag slot : ℕ) (D R E : ℤ) : List Bool :=
  word W (compressionSlabLower B d D R E tag) ++ word W (compressionSlabUpper B d D R E tag) ++
    vecStr W (compressionSlabRow B d D tag (compressionSlabRowNumber B d D tag slot)
      (compressionSlabNegative tag slot)) d

/-- The ordered list of integer entries, each of fixed length. -/
def compressionSlabTable (B : ℕ → ℕ → ℤ) (d W tag : ℕ) (D R E : ℤ) : List Bool :=
  (List.range (compressionSlabCount d tag)).flatMap fun slot =>
    compressionSlabTableEntry B d W tag slot D R E

private theorem tableRowNumber_unary {W Dim A Tag : List Bool → ℕ}
    {D : List Bool → ℤ} {B : List Bool → ℕ → ℕ → ℤ} {X : List Bool → List Bool}
    (hW : UnaryFn W) (hd : UnaryFn Dim) (htag : UnaryFn Tag) (hD : WordFn W D)
    (bD : ∀ z, |D z| ≤ (2 : ℤ) ^ A z) (hX : X ∈ FP)
    (hrep : ∀ z, X z = matStr (W z) (B z) (Dim z) (Dim z))
    (hB : ∀ z i, i < Dim z → ∀ j, j < Dim z → |B z i j| ≤ (2 : ℤ) ^ A z)
    (hwidth : ∀ z, compressionSlabWidth (Dim z) (A z) ≤ W z) :
    UnaryFn fun y => compressionSlabRowNumber (B (pairFst y)) (Dim (pairFst y))
      (D (pairFst y)) (Tag (pairFst y)) (pairSnd y).length := by
  have hmax := compressionInverseRowArgmax_unary hW hd hD bD hX hrep hB hwidth
  have hsmall := (FPPred.eq htag (UnaryFn.const 1)).comp pairFst_mem_FP
  have hlarge := (FPPred.eq htag (UnaryFn.const 2)).comp pairFst_mem_FP
  exact UnaryFn.ite hsmall (UnaryFn.idx.div (UnaryFn.const 2))
    (UnaryFn.ite hlarge (hmax.comp pairFst_mem_FP) (UnaryFn.const 0))

private theorem tableNegative_fpPred {Tag : List Bool → ℕ} (htag : UnaryFn Tag) :
    FPPred fun y => compressionSlabNegative (Tag (pairFst y)) (pairSnd y).length = true :=
  FPPred.of_iff
    (((FPPred.eq htag (UnaryFn.const 1)).comp pairFst_mem_FP).and
      (FPPred.eq (UnaryFn.idx.mod (UnaryFn.const 2)) (UnaryFn.const 1)))
    (fun _ => decide_eq_true_iff.symm)

/-- Computing the whole ordered list uses the same matrix and scalar programs as a single row. -/
theorem compressionSlabTable_mem_FP {W Dim A Tag : List Bool → ℕ}
    {D R E : List Bool → ℤ} {B : List Bool → ℕ → ℕ → ℤ} {X : List Bool → List Bool}
    (hW : UnaryFn W) (hd : UnaryFn Dim) (htag : UnaryFn Tag) (hD : WordFn W D)
    (hR : WordFn W R) (hE : WordFn W E) (bD : ∀ z, |D z| ≤ (2 : ℤ) ^ A z) (hX : X ∈ FP)
    (hrep : ∀ z, X z = matStr (W z) (B z) (Dim z) (Dim z))
    (hB : ∀ z i, i < Dim z → ∀ j, j < Dim z → |B z i j| ≤ (2 : ℤ) ^ A z)
    (hwidth : ∀ z, compressionSlabWidth (Dim z) (A z) ≤ W z) :
    (fun y => compressionSlabTable (B y) (Dim y) (W y) (Tag y) (D y) (R y) (E y)) ∈ FP := by
  have hcount : UnaryFn (fun y => compressionSlabCount (Dim y) (Tag y)) :=
    UnaryFn.ite (FPPred.eq htag (UnaryFn.const 1)) ((UnaryFn.const 2).mul hd) (UnaryFn.const 1)
  have hrow := tableRowNumber_unary hW hd htag hD bD hX hrep hB hwidth
  have hsign := tableNegative_fpPred htag
  have hlow := compressionSlabLower_wordFn hW hd htag hD hR hE bD hX hrep hB hwidth
  have hupp := compressionSlabUpper_wordFn hW hd htag hD hR hE bD hX hrep hB hwidth
  have hentries := compressionSlabRow_wordFn (A := fun y => A (pairFst (pairFst y)))
    (B := fun y => B (pairFst (pairFst y))) (hW.comp ctx₂_mem_FP) (hd.comp ctx₂_mem_FP)
    (htag.comp ctx₂_mem_FP) (hrow.comp pairFst_mem_FP) UnaryFn.idx (hsign.comp pairFst_mem_FP)
    (hD.comp ctx₂_mem_FP) (fun y => bD (pairFst (pairFst y))) (mem_FP_comp ctx₂_mem_FP hX)
    (fun y => hrep (pairFst (pairFst y))) (fun y => hB (pairFst (pairFst y)))
    (fun y => hwidth (pairFst (pairFst y)))
  have hvec := vecStr_mem_FP (W := fun y => W (pairFst y))
    (f := fun y i => compressionSlabRow (B (pairFst y)) (Dim (pairFst y)) (D (pairFst y))
      (Tag (pairFst y))
      (compressionSlabRowNumber (B (pairFst y)) (Dim (pairFst y)) (D (pairFst y))
        (Tag (pairFst y)) (pairSnd y).length)
      (compressionSlabNegative (Tag (pairFst y)) (pairSnd y).length) i)
    (hd.comp pairFst_mem_FP) hentries
  exact flatMap_range_mem_FP' (e := fun y slot =>
    compressionSlabTableEntry (B y) (Dim y) (W y) (Tag y) slot (D y) (R y) (E y))
    hcount (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP
      (hlow.comp pairFst_mem_FP) (hupp.comp pairFst_mem_FP)) hvec)

end Sandwich
