import SchubertSandwich.Paper.ConditionalDecoder.TargetReadoutTerms
import SchubertSandwich.Paper.ConditionalDecoder.OrderedBundleWords
import SchubertSandwich.Paper.ConditionalDecoder.ChartBundleExtension

/-! # Publish the two complete Hermitian coordinate blocks -/

noncomputable section

namespace Sandwich

open Complexity Encodings CompactIncidence

/-- Take the target entry from the appropriate saved incidence matrix. -/
def orderedTargetExpr {ι : Type*} {n : ℕ} (p q : MatrixWires ι n) (a : Fin (2 * (n * n))) :
    RationalWireExpr (ι ⊕ Fin (p.merge q).program.size) :=
  let ij := (targetIndexEquiv n).symm a
  let labels := if ij.1 = 0 then Sum.inl else Sum.inr
  (MatrixWires.saved (p.merge q) labels).hermitianRead ij.2.1 ij.2.2

private theorem chartHermitianExpr_spec {ι κ : Type*} {n m : ℕ} (p : LabelledWires ι κ)
    (labels : MatrixWireLabel n → κ) (order : κ ≃ Fin m)
    (index : ι → ℕ) (coordinates block : ℕ) (hindex : ∀ v, index v < coordinates)
    (lits : RationalProgramLiterals p.program) (i j : Fin n)
    (horder : ∀ (u v : Fin n) (b : Bool), (order (labels ((u, v), b))).val =
      chartMatrixSaveIndex n (block * (n * n * 2)) u.val v.val b) :
    chartHermitianTerm n coordinates (coordinates + p.program.size) block i.val j.val
      (pairSnd (chartWireTable p order index lits)) =
      ((MatrixWires.saved p labels).hermitianRead i j).chartWord (chartSegmentCoordinate
        coordinates index) := by
  let coord : ι ⊕ Fin p.program.size → ℕ := chartSegmentCoordinate coordinates index
  have valid (e : ι ⊕ Fin p.program.size) : coord e < coordinates + p.program.size := by
    cases e with
    | inl v => exact (hindex v).trans_le (Nat.le_add_right _ _)
    | inr g => exact Nat.add_lt_add_left g.isLt _
  unfold coord at valid
  have hread (u v : Fin n) (b : Bool) := chartMatrixSavedScalar_spec p order labels index
    coordinates
    (block * (n * n * 2)) lits u v b (horder u v b)
  have hbranch : j.val ≤ i.val ↔ i = j ∨ j < i := by
    rw [Nat.le_iff_lt_or_eq]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (Fin.ext h.symm)
    · rintro (h | h)
      · exact Or.inr (congrArg Fin.val h.symm)
      · exact Or.inl h
  by_cases h : i = j ∨ j < i
  · have a := hbranch.mpr h
    simp [chartHermitianTerm, MatrixWireExpr.hermitianRead, h, a, hread, MatrixWires.saved,
      chartBinaryWord_eq_expr _ _ valid]
    rw [chartLiteralWord_eq_expr (2⁻¹ : ℚ) (chartSegmentCoordinate coordinates index),
      chartBinaryWord_eq_expr _ _ valid]
  · have a := hbranch.not.mpr h
    simp [chartHermitianTerm, MatrixWireExpr.hermitianRead, h, a, hread, MatrixWires.saved,
      chartBinaryWord_eq_expr _ _ valid]
    rw [chartLiteralWord_eq_expr (2⁻¹ : ℚ) (chartSegmentCoordinate coordinates index),
      chartBinaryWord_eq_expr _ _ valid]

/-- Every decoded target row uses the paper's diagonal-first coordinate and matrix block. -/
theorem chartTargetTerm_spec {ι : Type*} {n : ℕ} (p q : MatrixWires ι n)
    (index : ι → ℕ) (coordinates : ℕ) (hindex : ∀ v, index v < coordinates)
    (lits : RationalProgramLiterals (p.merge q).program) (a : Fin (2 * (n * n))) :
    let order := ((chartMatrixOrder n).sumCongr (chartMatrixOrder n)).trans finSumFinEquiv
    let W := pairSnd (chartWireTable (p.merge q) order index lits)
    let ij := hermitianCoordinateDecode n (a.val % (n * n))
    chartHermitianTerm n coordinates (coordinates + (p.merge q).program.size) (a.val / (n * n))
      ij.1 ij.2 W = (orderedTargetExpr p q a).chartWord (chartSegmentCoordinate coordinates
        index) := by
  dsimp only
  unfold orderedTargetExpr
  dsimp only
  rw [← targetIndexEquiv_symm_fst_val, ← targetIndexEquiv_symm_row_val,
    ← targetIndexEquiv_symm_col_val]
  let b := ((targetIndexEquiv n).symm a).1
  let i := ((targetIndexEquiv n).symm a).2.1
  let j := ((targetIndexEquiv n).symm a).2.2
  let order := ((chartMatrixOrder n).sumCongr (chartMatrixOrder n)).trans finSumFinEquiv
  change chartHermitianTerm n coordinates (coordinates + (p.merge q).program.size) b.val i.val j.val
      (pairSnd (chartWireTable (p.merge q) order index lits)) =
    ((MatrixWires.saved (p.merge q) (if b = 0 then Sum.inl else Sum.inr)).hermitianRead i
      j).chartWord
      (chartSegmentCoordinate coordinates index)
  refine Fin.cases ?_ (fun k => ?_) b
  · exact chartHermitianExpr_spec (p.merge q) Sum.inl order index coordinates 0 hindex lits i j
      (fun u v x => by simpa only [zero_mul] using chartMatrixMergedOrder_left u v x)
  · refine Fin.cases ?_ (fun k => Fin.elim0 k) k
    exact chartHermitianExpr_spec (p.merge q) Sum.inr order index coordinates 1 hindex lits i j
      (fun u v x => by simpa only [one_mul] using chartMatrixMergedOrder_right u v x)

end Sandwich
