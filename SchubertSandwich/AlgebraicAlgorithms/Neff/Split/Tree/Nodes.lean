import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Tree.Record
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Padded.TreeCircuitCorrect

/-! # The padded binary tree of a child schedule carries the node invariant to every leaf -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial

/-- The bit-level children map of a child schedule: the two halves of its output. -/
def treeBitChildren (C : LayerSchedule)
    (a : Fin C.literalCount → Bool) : (Fin C.literalCount → Bool) × (Fin C.literalCount → Bool) :=
  (fun j => C.contents a C.depth j.val, fun j => C.contents a C.depth (C.literalCount + j.val))

/-- The child circuit lists the left and right child bits consecutively. -/
theorem treeBitChildren_computes (C : LayerSchedule) (hres : C.resultCount = 2 * C.literalCount)
    (a : Fin C.literalCount → Bool) (i : Fin (2 * C.literalCount)) :
    C.circuit.eval (id a) (Fin.cast hres.symm i) =
      carryInputs (id (treeBitChildren C a).1) (id (treeBitChildren C a).2) i := by
  rw [LayerSchedule.eval_eq_contents]
  unfold carryInputs treeBitChildren
  by_cases h : i.val < C.literalCount
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    rfl
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    change C.contents a C.depth i.val = C.contents a C.depth (C.literalCount + (i.val -
      C.literalCount))
    congr 1
    omega

/-- The output of the padded tree schedule, in contents form. -/
theorem binaryTreeSchedule_contents (C : LayerSchedule) (hres : C.resultCount = 2 * C.literalCount)
    (root : Fin C.literalCount → Bool) (depth : ℕ) (node : Fin (2 ^ depth))
    (bit : Fin C.literalCount) :
    (binaryTreeSchedule C depth).contents root (binaryTreeSchedule C depth).depth
      (node.val * C.literalCount + bit.val) =
      paddedBinaryNode (treeBitChildren C) root depth node bit := by
  have h := binaryTreeSchedule_eval (A := Fin C.literalCount → Bool) C hres id
    (treeBitChildren C) (treeBitChildren_computes C hres) root depth node bit
  rw [LayerSchedule.eval_eq_contents] at h
  exact h

/-- A relation preserved by one split step holds at every padded node. -/
theorem paddedBinaryNode_induction {A B : Type*} (bitChildren : A → A × A) (mathChildren
    : B → B × B)
    (Inv : A → B → Prop)
    (step : ∀ a P, Inv a P → Inv (bitChildren a).1 (mathChildren P).1 ∧
      Inv (bitChildren a).2 (mathChildren P).2)
    {a : A} {P : B} (h : Inv a P) (level : ℕ) (index : Fin (2 ^ level)) :
    Inv (paddedBinaryNode bitChildren a level index) (paddedBinaryNode mathChildren P level
      index) := by
  induction level with
  | zero => simpa only [paddedBinaryNode_zero] using h
  | succ level ih =>
    rw [paddedBinaryNode_succ, paddedBinaryNode_succ]
    have hp := ih ⟨index.val / 2, (Nat.div_lt_iff_lt_mul (by decide)).mpr (by
      simpa only [pow_succ] using index.isLt)⟩
    have hs := step _ _ hp
    unfold pairedChild
    split
    · exact hs.1
    · exact hs.2

/-- The constant node `1` is Valid for every budget. -/
theorem _root_.PolynomialSystems.NeffRecursionBudget.valid_one (b : NeffRecursionBudget)
    (radius separation : ℝ) :
    b.Valid radius separation 1 where
  degree_le := by simp
  monic := monic_one
  separable := by simp
  bounded z hz := by simp at hz
  separated z _ hz := by simp at hz

/-- Padded children of a Valid node are Valid. -/
theorem _root_.PolynomialSystems.NeffRecursionBudget.valid_paddedChildren {b : NeffRecursionBudget}
    {radius separation : ℝ}
    (hguard : b.Guard radius separation) {P : ℚ[X]} (hP : b.Valid radius separation P) :
    b.Valid radius separation (neffPaddedChildren b.split P).1 ∧
      b.Valid radius separation (neffPaddedChildren b.split P).2 := by
  unfold neffPaddedChildren
  split
  · exact ⟨hP, b.valid_one radius separation⟩
  · rename_i h
    have hs := NeffRecursionBudget.split_step hguard hP (by omega)
    exact ⟨hs.1, hs.2.1⟩

/-- The padded node at a valid address is the corresponding entry of the padded layer. -/
theorem paddedBinaryNode_eq_getD {A : Type*} (children : A → A × A) (root default : A)
    (level : ℕ) (index : Fin (2 ^ level)) :
    paddedBinaryNode children root level index =
      (paddedBinaryLayer children root level).getD index.val default := by
  have hl : index.val < (paddedBinaryLayer children root level).length := by
    rw [paddedBinaryLayer_length]
    exact index.isLt
  unfold paddedBinaryNode
  rw [List.getD_eq_getElem _ _ hl, List.getD_eq_getElem _ _ hl]

end RelativizedClasses
