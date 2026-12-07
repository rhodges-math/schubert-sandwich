import SchubertSandwich.AlgebraicAlgorithms.Renegar.Geometry.ExpandedBlockFields

/-! # The next quantified block in right-to-left elimination order -/

namespace PolynomialSystems

open Complexity RelativizedClasses

private theorem qeReadBlocks_length (limit count : ℕ) (word : List Bool) :
    (qeReadBlocks limit count word).length = min limit count := by
  induction limit generalizing count word with
  | zero => simp [qeReadBlocks]
  | succ limit ih =>
    cases count with
    | zero => simp [qeReadBlocks]
    | succ count =>
      simp only [qeReadBlocks, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel,
        List.length_cons, ih]
      omega

private theorem qeDecodedBlockCount_directory (limit : ℕ) :
    DirectoryNat (fun raw => (qeDecodedShape limit raw).blocks.length) := by
  refine ((DirectoryNat.constant limit).min (DirectoryNat.read qeFieldBits_mem_FP)).congr ?_
  intro raw
  change min limit (qeDecodedBlockCount raw) =
    (qeReadBlocks limit (qeDecodedBlockCount raw) (qeFieldTail raw)).length
  exact (qeReadBlocks_length _ _ _).symm

/-- The number of block descriptions is compactly readable. -/
theorem qeExpandedBlockCount_directory (limit : ℕ) :
    DirectoryNat (fun packet => (qeExpandedShape limit packet).blocks.length) := by
  refine (DirectoryNat.branch (qeExpandedShapeFits_fpPred limit)
    ((qeDecodedBlockCount_directory limit).comp pairFst_mem_FP) (DirectoryNat.constant 0)).congr ?_
  intro packet
  by_cases fits : qeExpandedShapeFits limit packet <;> simp [qeExpandedShape, fits]

/-- A stage reads its block from the right, with zero width on inactive stages. -/
def renegarBlockWidthFromRight (shape : RealQEShape) (j : ℕ) : ℕ :=
  if j < shape.blocks.length then qeReadWidthAt shape.blocks (shape.blocks.length - (j + 1))
  else 0

private theorem readWidthAt_le_total (blocks : List (RealQuantifier × ℕ)) (i : ℕ) :
    qeReadWidthAt blocks i ≤ quantifiedVariableCount blocks := by
  induction blocks generalizing i with
  | nil => exact Nat.zero_le _
  | cons block blocks ih =>
    rcases block with ⟨tag, width⟩
    cases i with
    | zero => exact Nat.le_add_right _ _
    | succ j => exact (ih j).trans (Nat.le_add_left _ _)

/-- No active block is larger than the full quantified dimension. -/
theorem renegarBlockWidthFromRight_le (shape : RealQEShape) (j : ℕ) :
    renegarBlockWidthFromRight shape j ≤ quantifiedVariableCount shape.blocks := by
  unfold renegarBlockWidthFromRight
  split
  · exact readWidthAt_le_total _ _
  · exact Nat.zero_le _

/-- The width equals the width in the chosen suffix position. -/
theorem renegarBlockWidthFromRight_get (shape : RealQEShape) {j : ℕ}
    (active : j < shape.blocks.length) :
    renegarBlockWidthFromRight shape j =
      (shape.blocks[shape.blocks.length - (j + 1)]'(by omega)).2 := by
  rw [renegarBlockWidthFromRight, ite_eq_left active, qeReadWidthAt,
    List.getElem?_eq_getElem (by omega)]
  rfl

private theorem qeReadWidthAt_dynamic_directory (limit : ℕ) {index count : List Bool → ℕ}
    {word : List Bool → List Bool} (hi : DirectoryNat index) (hc : DirectoryNat count)
    (hw : word ∈ FP) :
    DirectoryNat (fun raw => qeReadWidthAt (qeReadBlocks limit (count raw) (word raw))
      (index raw)) := by
  induction limit generalizing index count word with
  | zero => exact DirectoryNat.constant 0
  | succ limit ih =>
    have first := DirectoryNat.read (mem_FP_comp hw qeBlockWidth_mem_FP)
    have rest := ih (hi.sub (DirectoryNat.constant 1)) (hc.sub (DirectoryNat.constant 1))
      (mem_FP_comp hw qeBlockTail_mem_FP)
    apply (DirectoryNat.branch (hc.eq (DirectoryNat.constant 0)) (DirectoryNat.constant 0)
      (DirectoryNat.branch (hi.eq (DirectoryNat.constant 0)) first rest)).congr
    intro raw
    by_cases empty : count raw = 0
    · simp only [empty, ite_true, qeReadBlocks, qeReadWidthAt, List.getElem?_nil, Option.map_none,
        Option.getD_none]
    · by_cases zero : index raw = 0
      · simp only [empty, zero, ite_false, ite_true, qeReadBlocks, qeReadWidthAt, qeBlock,
          List.getElem?_cons_zero, Option.map_some, Option.getD_some, Function.comp_apply]
      · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero zero
        simp only [empty, hj, Nat.succ_ne_zero, ite_false, qeReadBlocks, qeReadWidthAt,
          List.getElem?_cons_succ, Nat.succ_sub_one, Function.comp_apply]

private theorem decodedWidthFromRight_directory (limit j : ℕ) :
    DirectoryNat (fun raw => renegarBlockWidthFromRight (qeDecodedShape limit raw) j) := by
  let count := qeDecodedBlockCount_directory limit
  let index := count.sub (DirectoryNat.constant (j + 1))
  have width := qeReadWidthAt_dynamic_directory limit index
    (DirectoryNat.read qeFieldBits_mem_FP) qeFieldTail_mem_FP
  exact DirectoryNat.branch ((DirectoryNat.constant j).lt count) width (DirectoryNat.constant 0)

/-- Each fixed stage's block width is available in unary without expanding coefficient data. -/
theorem qeExpandedWidthFromRight_unary (limit j : ℕ) :
    UnaryFn (fun packet => renegarBlockWidthFromRight (qeExpandedShape limit packet) j) :=
  expandedField_unary limit (fun shape => renegarBlockWidthFromRight shape j)
    (decodedWidthFromRight_directory limit j)
    (fun shape => (renegarBlockWidthFromRight_le shape j).trans (by
      unfold RealQEShape.geometrySize
      omega)) rfl

/-- The active-stage test distinguishes an absent block from a block of width zero. -/
theorem qeExpandedStageActive_fpPred (limit j : ℕ) :
    FPPred (fun packet => j < (qeExpandedShape limit packet).blocks.length) :=
  (DirectoryNat.constant j).lt (qeExpandedBlockCount_directory limit)

end PolynomialSystems
