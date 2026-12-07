import SchubertSandwich.Permanents.WeightedCodeCoordinates

/-! # Encoded edges incident to the original vertices

The lowest binary digit gives the direct original edge. Higher digits enter prefixes
from the original source, and the lowest-stage branches return to the original target.
-/

namespace Permanents

open LinearProgramming

/-- The original block of the encoded graph equals the terminal network's original block. -/
theorem weightedCode_old_old (n W : ℕ) (A : Matrix (Fin n) (Fin n) ℕ) (i j : Fin n) :
    (if weightedGraphBit (weightedMatrixCode n W A)
      (weightedCodeEquiv n W A (.inl i)).val (weightedCodeEquiv n W A (.inl j)).val
      then 1 else 0 : ℕ) =
      weightedNetworkMatrix W (n * n) (le_refl _) A (.inl i) (.inl j) := by
  have hc : i.val * n + j.val < n * n := by
    calc
      _ < i.val * n + n := Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n i.isLt
  rw [weightedCodeEquiv_old, weightedCodeEquiv_old]
  simp only [weightedGraphBit, weightedOrder_code, weightedWidth_code,
    ite_eq_left i.isLt, ite_eq_left j.isLt, weightedNetworkMatrix, ite_eq_left hc]
  rw [weightedWordAt_code W A i j, word_natCast]
  cases W with
  | zero => rfl
  | succ W =>
    simp only [Nat.succ_pos, decide_true, Bool.true_and]
    cases hbit : (Nat.toBitsLE (W + 1) (A i j))[0]?.getD false <;>
      simpa [List.head?_eq_getElem?] using (congrArg Bool.toNat hbit).symm

/-- The lowest private branches return to their original matrix row. -/
theorem weightedCode_old_private (n W : ℕ) (A : Matrix (Fin n) (Fin n) ℕ)
    (i : Fin n) (edge : Fin (n * n)) (stage : Fin W) (part : Fin 3) :
    (if weightedGraphBit (weightedMatrixCode n W A)
      (weightedCodeEquiv n W A (.inl i)).val
      (weightedCodeEquiv n W A (.inr (edge, stage, part))).val then 1 else 0 : ℕ) =
      weightedNetworkMatrix W (n * n) (le_refl _) A (.inl i) (.inr (edge, stage, part)) := by
  let v := 3 * (edge.val * W + stage.val) + part.val
  have hpos : (weightedCodeEquiv n W A (.inr (edge, stage, part))).val = n + v := by
    rw [weightedCodeEquiv_private]
    dsimp only [v]
    omega
  have hcol : ¬n + v < n := by omega
  have hcoord := weightedPrivate_coordinates W edge.val stage part
  change v / (3 * W) = edge.val ∧ v / 3 % W = stage.val ∧ v % 3 = part.val at hcoord
  have heq : edge.val / n = i.val ↔ i = (weightedNetworkEdge (le_refl (n * n)) edge).1 := by
    rw [← (weightedNetworkEdge_coordinates edge).1]
    exact ⟨fun h => Fin.ext h.symm, fun h => by rw [h]⟩
  rw [weightedCodeEquiv_old, hpos]
  simp only [weightedGraphBit, weightedOrder_code, weightedWidth_code,
    ite_eq_left i.isLt, ite_eq_right hcol, Nat.add_sub_cancel_left,
    hcoord.1, hcoord.2.1, hcoord.2.2, weightedNetworkMatrix]
  simp [heq]

/-- Higher binary digits enter private prefixes from precisely their original source column. -/
theorem weightedCode_private_old (n W : ℕ) (A : Matrix (Fin n) (Fin n) ℕ)
    (edge : Fin (n * n)) (stage : Fin W) (part : Fin 3) (j : Fin n) :
    (if weightedGraphBit (weightedMatrixCode n W A)
      (weightedCodeEquiv n W A (.inr (edge, stage, part))).val
      (weightedCodeEquiv n W A (.inl j)).val then 1 else 0 : ℕ) =
      weightedNetworkMatrix W (n * n) (le_refl _) A (.inr (edge, stage, part)) (.inl j) := by
  let v := 3 * (edge.val * W + stage.val) + part.val
  have hpos : (weightedCodeEquiv n W A (.inr (edge, stage, part))).val = n + v := by
    rw [weightedCodeEquiv_private]
    dsimp only [v]
    omega
  have hrow : ¬n + v < n := by omega
  have hcoord := weightedPrivate_coordinates W edge.val stage part
  change v / (3 * W) = edge.val ∧ v / 3 % W = stage.val ∧ v % 3 = part.val at hcoord
  have heq : edge.val % n = j.val ↔ j = (weightedNetworkEdge (le_refl (n * n)) edge).2 := by
    rw [← (weightedNetworkEdge_coordinates edge).2]
    exact ⟨fun h => Fin.ext h.symm, fun h => by rw [h]⟩
  have hp : part.val = 0 ↔ part = 0 := by
    exact ⟨fun h => Fin.ext h, fun h => by rw [h]; rfl⟩
  rw [hpos, weightedCodeEquiv_old]
  simp only [weightedGraphBit, weightedOrder_code, weightedWidth_code,
    ite_eq_right hrow, ite_eq_left j.isLt, Nat.add_sub_cancel_left,
    hcoord.1, hcoord.2.1, hcoord.2.2, weightedNetworkMatrix]
  rw [← (weightedNetworkEdge_coordinates edge).1,
    weightedWordAt_code W A (weightedNetworkEdge (le_refl (n * n)) edge).1 j, word_natCast]
  by_cases hpart : part = 0
  · subst part
    by_cases hj : j = (weightedNetworkEdge (le_refl (n * n)) edge).2
    · subst j
      by_cases hs : stage.val + 1 < W
      · simp only [Fin.val_zero, heq, eq_self, ite_true, hs, and_true,
          decide_true, Bool.true_and]
        cases (Nat.toBitsLE W (A (weightedNetworkEdge (le_refl (n * n)) edge).1
          (weightedNetworkEdge (le_refl (n * n)) edge).2))[stage.val + 1]?.getD false <;>
          simp
      · simp [hs]
    · simp [heq, hj]
  · simp [hp, hpart]

end Permanents
