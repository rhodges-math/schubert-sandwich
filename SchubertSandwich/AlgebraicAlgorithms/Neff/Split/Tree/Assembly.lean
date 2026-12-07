import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Tree.Nodes
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Tree.Leaf

/-! # The padded tree followed by the leaf bank, and its correctness for one shape -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial

/-- Load leaf block `b` from tree node `b` (blocks of width `W` in the tree output). -/
def treeLeafRoute (W leafWidth wire : ℕ) : AddressedGate :=
  if wire % leafWidth < W then .copy (wire / leafWidth * W + wire % leafWidth) else .constant false

/-- Compact the leaf results from blocks of the leaf width to blocks of the slot width. -/
def treeCompactRoute (R leafWidth wire : ℕ) : AddressedGate :=
  .copy (wire / R * leafWidth + wire % R)

/-- The full schedule: padded tree of the child schedule, then one leaf per slot, then
compaction. -/
abbrev neffTreeSchedule (C : LayerSchedule) (q d : ℕ) : LayerSchedule :=
  ((binaryTreeSchedule C d).routeInto ((leafSchedule q).replicate (2 ^ d))
      (treeLeafRoute (scaledPolynomialRecordWidth q) (leafSchedule q).width)).routeInto
    (bitSource (2 ^ d * neffRealSplitRecordWidth q))
    (treeCompactRoute (neffRealSplitRecordWidth q) (leafSchedule q).width)

/-- The node invariant along the tree: Valid node, record invariant, record bits. -/
def NeffTreeInv (C : LayerSchedule) (q n B : ℕ) (hLit : C.literalCount = scaledPolynomialRecordWidth
    q)
    (b : NeffRecursionBudget) (radius separation : ℝ) (a : Fin C.literalCount → Bool) (P : ℚ[X]) :
    Prop :=
  ∃ rec : GaussianScaledPolynomial, b.Valid radius separation P ∧ NeffNodeRecord n B rec P ∧
    a = fun k => scaledPolynomialRecordBits rec (Fin.cast hLit k)

/-- The two child outputs preserve the split-tree invariant for valid polynomial records. -/
theorem neffTreeInv_step (C : LayerSchedule) (q n B : ℕ) (hLit : C.literalCount
    = scaledPolynomialRecordWidth q)
    (b : NeffRecursionBudget) {radius separation : ℝ} (hguard : b.Guard radius separation)
    (step : ∀ (P : ℚ[X]) (rec : GaussianScaledPolynomial),
      b.Valid radius separation P → NeffNodeRecord n B rec P →
      ∃ left right : GaussianScaledPolynomial,
        NeffNodeRecord n B left (neffPaddedChildren b.split P).1 ∧
        NeffNodeRecord n B right (neffPaddedChildren b.split P).2 ∧
        ∀ i : Fin (2 * scaledPolynomialRecordWidth q),
          C.contents (fun k => scaledPolynomialRecordBits rec (Fin.cast hLit k)) C.depth i.val =
            carryInputs (scaledPolynomialRecordBits left) (scaledPolynomialRecordBits right) i)
    (a : Fin C.literalCount → Bool) (P : ℚ[X]) (h : NeffTreeInv C q n B hLit b radius
      separation a P) :
    NeffTreeInv C q n B hLit b radius separation (treeBitChildren C a).1 (neffPaddedChildren
      b.split P).1 ∧
    NeffTreeInv C q n B hLit b radius separation (treeBitChildren C a).2 (neffPaddedChildren
      b.split P).2 := by
  obtain ⟨rec, hv, hr, rfl⟩ := h
  obtain ⟨left, right, hl, hrr, hbits⟩ := step P rec hv hr
  have hvc := NeffRecursionBudget.valid_paddedChildren hguard hv
  refine ⟨⟨left, hvc.1, hl, ?_⟩, ⟨right, hvc.2, hrr, ?_⟩⟩
  · funext k
    have hkW : k.val < scaledPolynomialRecordWidth q := hLit ▸ k.isLt
    have hk : k.val < 2 * scaledPolynomialRecordWidth q := by omega
    have e := hbits ⟨k.val, hk⟩
    change C.contents _ C.depth k.val = _
    refine e.trans ?_
    unfold carryInputs
    rw [dite_eq_left hkW]
    rfl
  · funext k
    have hkW : k.val < scaledPolynomialRecordWidth q := hLit ▸ k.isLt
    have hk : scaledPolynomialRecordWidth q + k.val < 2 * scaledPolynomialRecordWidth q := by
      omega
    have e := hbits ⟨scaledPolynomialRecordWidth q + k.val, hk⟩
    change C.contents _ C.depth (C.literalCount + k.val) = _
    rw [show C.literalCount + k.val = scaledPolynomialRecordWidth q + k.val from congrArg
      (· + k.val) hLit]
    refine e.trans ?_
    unfold carryInputs
    rw [dite_eq_right (show ¬ (scaledPolynomialRecordWidth q + k.val < scaledPolynomialRecordWidth
      q) by omega)]
    congr 1
    exact Fin.ext (by simp)

end RelativizedClasses
