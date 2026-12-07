import SchubertSandwich.Permanents.WeightedCodeCoordinates
import Mathlib.Tactic.Tauto

/-! # Encoded adjacency within and between private blocks

Private blocks interact only through the original vertices. Within one block their
flat quotient coordinates identify exactly the loops, two branches and stage returns.
-/

namespace Permanents

private theorem privateBlockLogic (E S P N Q Z M L : Prop) :
    ((E ∧ S ∧ P) ∨ E ∧ ((N ∧ Q ∧ S) ∨ (Z ∧ M ∧ L))) ↔
      E ∧ ((S ∧ P) ∨ (S ∧ Q ∧ N) ∨ (Z ∧ L ∧ M)) := by tauto

private theorem graph_private_block (code : List Bool) (v w : ℕ) :
    let n := weightedOrder code
    let W := weightedWidth code
    (if weightedGraphBit code (n + v) (n + w) then 1 else 0 : ℕ) =
      if n + v = n + w ∨ v / (3 * W) = w / (3 * W) ∧
        ((0 < v % 3 ∧ w % 3 = 0 ∧ v / 3 % W = w / 3 % W) ∨
          (v % 3 = 0 ∧ 0 < w % 3 ∧ w / 3 % W = v / 3 % W + 1)) then 1 else 0 := by
  dsimp only
  have hr : ¬weightedOrder code + v < weightedOrder code := by omega
  have hc : ¬weightedOrder code + w < weightedOrder code := by omega
  simp only [weightedGraphBit, ite_eq_right hr, ite_eq_right hc,
    Nat.add_sub_cancel_left, decide_eq_true_eq]

/-- The encoded private adjacency equals the terminal network's private block. -/
theorem weightedCode_private_private (n W : ℕ) (A : Matrix (Fin n) (Fin n) ℕ)
    (edge edge' : Fin (n * n)) (stage stage' : Fin W) (part part' : Fin 3) :
    (if weightedGraphBit (weightedMatrixCode n W A)
      (weightedCodeEquiv n W A (.inr (edge, stage, part))).val
      (weightedCodeEquiv n W A (.inr (edge', stage', part'))).val then 1 else 0 : ℕ) =
      weightedNetworkMatrix W (n * n) (le_refl _) A
        (.inr (edge, stage, part)) (.inr (edge', stage', part')) := by
  let v := 3 * (edge.val * W + stage.val) + part.val
  let w := 3 * (edge'.val * W + stage'.val) + part'.val
  have hpos : (weightedCodeEquiv n W A (.inr (edge, stage, part))).val = n + v := by
    rw [weightedCodeEquiv_private]
    dsimp only [v]
    omega
  have hpos' : (weightedCodeEquiv n W A (.inr (edge', stage', part'))).val = n + w := by
    rw [weightedCodeEquiv_private]
    dsimp only [w]
    omega
  have hv := weightedPrivate_coordinates W edge.val stage part
  have hw := weightedPrivate_coordinates W edge'.val stage' part'
  change v / (3 * W) = edge.val ∧ v / 3 % W = stage.val ∧ v % 3 = part.val at hv
  change w / (3 * W) = edge'.val ∧ w / 3 % W = stage'.val ∧ w % 3 = part'.val at hw
  have hdiag : n + v = n + w ↔ edge = edge' ∧ stage.val = stage'.val ∧ part = part' := by
    constructor
    · intro h
      have he : (weightedCodeEquiv n W A (.inr (edge, stage, part))).val =
          (weightedCodeEquiv n W A (.inr (edge', stage', part'))).val := by rw [hpos, hpos', h]
      have hvertices := (weightedCodeEquiv n W A).injective (Fin.ext he)
      have ht : edge = edge' ∧ stage = stage' ∧ part = part' := by
        simpa only [Sum.inr.injEq, Prod.mk.injEq] using hvertices
      exact ⟨ht.1, congrArg Fin.val ht.2.1, ht.2.2⟩
    · rintro ⟨rfl, hs, rfl⟩
      have hstage : stage = stage' := Fin.ext hs
      subst stage'
      rfl
  have heq : edge.val = edge'.val ↔ edge = edge' := Fin.val_inj
  have hp : part.val = 0 ↔ part = 0 := ⟨fun h => Fin.ext h, fun h => by rw [h]; rfl⟩
  have hq : part'.val = 0 ↔ part' = 0 := ⟨fun h => Fin.ext h, fun h => by rw [h]; rfl⟩
  have hp' : 0 < part.val ↔ part ≠ 0 := Nat.pos_iff_ne_zero.trans (not_congr hp)
  have hq' : 0 < part'.val ↔ part' ≠ 0 := Nat.pos_iff_ne_zero.trans (not_congr hq)
  rw [hpos, hpos']
  have hraw : (if weightedGraphBit (weightedMatrixCode n W A) (n + v) (n + w)
      then 1 else 0 : ℕ) =
      if n + v = n + w ∨ v / (3 * W) = w / (3 * W) ∧
        ((0 < v % 3 ∧ w % 3 = 0 ∧ v / 3 % W = w / 3 % W) ∨
          (v % 3 = 0 ∧ 0 < w % 3 ∧ w / 3 % W = v / 3 % W + 1)) then 1 else 0 := by
    simpa only [weightedOrder_code, weightedWidth_code] using
      graph_private_block (weightedMatrixCode n W A) v w
  rw [hraw]
  simp only [hv.1, hv.2.1, hv.2.2, hw.1, hw.2.1, hw.2.2, weightedNetworkMatrix,
    hdiag, heq, hp, hq, hp', hq']
  simp only [privateBlockLogic]

end Permanents
