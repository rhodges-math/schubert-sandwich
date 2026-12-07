import SchubertSandwich.AlgebraicAlgorithms.Renegar.Geometry.BlockParametersAgreement

/-! # Quantifier polarity at a compactly addressed projection stage -/

namespace PolynomialSystems

open Complexity RelativizedClasses

private def readUniversalAt (blocks : List RealBlock) (i : ℕ) : Bool :=
  ((blocks[i]?).map (fun b => polarityBit b.1)).getD false

private theorem readUniversalAt_fpPred (limit : ℕ) {index count : List Bool → ℕ}
    {word : List Bool → List Bool} (hi : DirectoryNat index) (hc : DirectoryNat count)
    (hw : word ∈ FP) :
    FPPred (fun x => readUniversalAt (qeReadBlocks limit (count x) (word x)) (index x) = true) := by
  induction limit generalizing index count word with
  | zero =>
    exact (FPPred.const False).of_iff (fun _ => by simp [qeReadBlocks, readUniversalAt])
  | succ limit ih =>
    have head := FPPred.getBit hw (UnaryFn.const 0)
    have tail := ih (hi.sub (.constant 1)) (hc.sub (.constant 1))
      (mem_FP_comp hw qeBlockTail_mem_FP)
    apply ((hc.eq (.constant 0)).not.and
      (((hi.eq (.constant 0)).and head).or ((hi.eq (.constant 0)).not.and tail))).of_iff
    intro x
    by_cases empty : count x = 0
    · simp only [empty, not_true_eq_false, false_and, qeReadBlocks, ite_true, readUniversalAt,
        List.getElem?_nil, Option.map_none, Option.getD_none, Bool.false_eq_true]
    · by_cases first : index x = 0
      · simp only [empty, first, not_false_eq_true, true_and, not_true_eq_false, false_and,
        or_false,
          qeReadBlocks, readUniversalAt, ite_false, List.getElem?_cons_zero, Option.map_some,
            Option.getD_some]
        unfold qeBlock
        cases h : word x with
        | nil => rfl
        | cons b rest => cases b <;> rfl
      · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero first
        simp only [empty, hj, Nat.succ_ne_zero, not_false_eq_true, true_and, false_and, false_or,
          Nat.succ_sub_one, qeReadBlocks, ite_false, readUniversalAt, List.getElem?_cons_succ,
          Function.comp_apply]

/-- Inactive stages default to the existential polarity. -/
def renegarUniversalFromRight (shape : RealQEShape) (stage : ℕ) : Bool :=
  if stage < shape.blocks.length then readUniversalAt shape.blocks (shape.blocks.length -
    (stage + 1))
  else false

/-- At an active stage the shape's Boolean polarity is the tag of the selected quantifier. -/
theorem renegarUniversalFromRight_eq (shape : RealQEShape) {stage : ℕ}
    (active : stage < shape.blocks.length) :
    renegarUniversalFromRight shape stage = polarityBit (renegarBlockFromRight shape stage
      active).1 := by
  rw [renegarUniversalFromRight, ite_eq_left active, readUniversalAt, List.getElem?_eq_getElem
    (by omega)]
  rfl

/-- The polarity of a fixed stage of the expanded prefix is decidable in polynomial time. -/
theorem qeExpandedUniversalFromRight_fpPred (limit stage : ℕ) :
    FPPred (fun x => renegarUniversalFromRight (qeExpandedShape limit x) stage = true) := by
  let count := qeExpandedBlockCount_directory limit
  let index := count.sub (.constant (stage + 1))
  let rawCount := DirectoryNat.read (mem_FP_comp pairFst_mem_FP qeFieldBits_mem_FP)
  let rawWord := mem_FP_comp pairFst_mem_FP qeFieldTail_mem_FP
  apply ((qeExpandedStageActive_fpPred limit stage).and
    (readUniversalAt_fpPred limit index rawCount rawWord)).of_iff
  intro x
  by_cases h : stage < (qeExpandedShape limit x).blocks.length
  · have fit : qeExpandedShapeFits limit x := by
      by_contra hf
      simp [qeExpandedShape, hf] at h
    have hShape : qeExpandedShape limit x = qeDecodedShape limit (pairFst x) := ite_eq_left fit
    rw [renegarUniversalFromRight, ite_eq_left h]
    refine ⟨fun p => ?_, fun p => ⟨h, ?_⟩⟩
    · simpa only [hShape, qeDecodedShape, qeDecodedBlockCount, Function.comp_apply] using p.2
    · simpa only [hShape, qeDecodedShape, qeDecodedBlockCount, Function.comp_apply] using p
  · simp only [h, false_and, renegarUniversalFromRight, ite_false, Bool.false_eq_true]

end PolynomialSystems
