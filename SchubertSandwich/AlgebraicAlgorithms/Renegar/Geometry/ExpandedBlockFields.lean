import SchubertSandwich.AlgebraicAlgorithms.Renegar.Geometry.ExpandedShape

/-! # Individual quantifier block fields on the expanded geometry packet -/

namespace PolynomialSystems

open Complexity RelativizedClasses

/-- A quantifier block width, with zero for an unavailable block. -/
def qeReadWidthAt (blocks : List (RealQuantifier × ℕ)) (i : ℕ) : ℕ :=
  ((blocks[i]?).map Prod.snd).getD 0

private theorem qeReadWidthAt_directory (limit i : ℕ) {n : List Bool → ℕ}
    {word : List Bool → List Bool} (hn : DirectoryNat n) (hw : word ∈ FP) :
    DirectoryNat (fun x => qeReadWidthAt (qeReadBlocks limit (n x) (word x)) i) := by
  induction limit generalizing i n word with
  | zero => exact DirectoryNat.constant 0
  | succ limit ih =>
    by_cases first : i = 0
    · subst i
      have now := DirectoryNat.read (mem_FP_comp hw qeBlockWidth_mem_FP)
      apply (DirectoryNat.branch (hn.eq (DirectoryNat.constant 0)) (DirectoryNat.constant
        0) now).congr
      intro x
      by_cases e : n x = 0 <;> simp only [qeReadBlocks, qeReadWidthAt, qeBlock,
        e, ite_true, ite_false, List.getElem?_nil, List.getElem?_cons_zero, Option.map_none,
        Option.map_some, Option.getD_none, Option.getD_some, Function.comp_apply]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero first
      have next := ih j (hn.sub (DirectoryNat.constant 1)) (mem_FP_comp hw qeBlockTail_mem_FP)
      apply (DirectoryNat.branch (hn.eq (DirectoryNat.constant 0)) (DirectoryNat.constant
        0) next).congr
      intro x
      by_cases e : n x = 0
      · simp only [qeReadBlocks, qeReadWidthAt, e, ite_true,
          List.getElem?_nil, Option.map_none, Option.getD_none]
      · simp only [qeReadBlocks, qeReadWidthAt, e, ite_false, List.getElem?_cons_succ,
        Function.comp_apply]

private theorem qeReadWidthAt_le (blocks : List (RealQuantifier × ℕ)) (i : ℕ) :
    qeReadWidthAt blocks i ≤ quantifiedVariableCount blocks := by
  induction blocks generalizing i with
  | nil => exact Nat.zero_le _
  | cons current rest ih =>
    rcases current with ⟨q, width⟩
    cases i with
    | zero => exact Nat.le_add_right _ _
    | succ j => exact (ih j).trans (Nat.le_add_left _ _)

end PolynomialSystems
