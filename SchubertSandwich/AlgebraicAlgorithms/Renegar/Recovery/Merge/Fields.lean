import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Merge.Cramer
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Merge.Values

/-! # Exact active and exponent fields from the two packed child tables -/

namespace RelativizedClasses

open PolynomialSystems

/-- A tensor query row is marked active exactly when both of its child query indices are active. -/
theorem recoveryTensorQueryFrame_active
    {l r : ℕ} (q k slots aux : ℕ) (input : Fin (recoveryPairLayout q k slots aux).seed.literalCount
      → Bool)
    (pL : Fin l → Fin (2 ^ k) → SignType) (eL : Fin l → Fin (2 ^ k) → Fin 3)
    (pR : Fin r → Fin (2 ^ k) → SignType) (eR : Fin r → Fin (2 ^ k) → Fin 3)
    (hL : RecoveryChildPacked ((recoveryPairLayout q k slots aux).seed.contents input 0) 0
      slots pL eL)
    (hR : RecoveryChildPacked ((recoveryPairLayout q k slots aux).seed.contents input 0)
      (recoveryPairLayout q k slots aux).childWidth slots pR eR) (row : ℕ) :
    let L := recoveryPairLayout q k slots aux
    let F := recoveryTensorQueryFrame L k
    F.contents input F.depth (recoveryTensorActive L row) = recoveryTensorPresent L l r row := by
  intro L F
  by_cases h : row < L.slots * L.slots
  · let slot : Fin (slots * slots) := ⟨row, h⟩
    let pair := signTensorPair (left := slots) (right := slots) slot
    let bit : Fin L.parentQueryBits := ⟨0, by change 0 < _ + _ + 1; omega⟩
    let i : Fin L.queryTensor.resultCount := ⟨row * L.parentQueryBits + bit.val,
      block_address_lt slot bit⟩
    have hRead := recoveryTensorQueryFrame_query L k input i
    change F.contents input F.depth (row * L.parentQueryBits + 0) = _ at hRead
    rw [recoveryTensorActive, ite_eq_left h, ← Nat.add_zero (row * L.parentQueryBits), hRead]
    rw [signMergePairQueryRead, signMergePairQueryInput_eq, ← L.queryTensor.eval_eq_contents _ i]
    have hValue := signTensorPayload_eval
      (fun j : Fin L.queryWidth => L.seed.contents input 0 (L.patternWidth + j.val))
      (fun j : Fin L.queryWidth => L.seed.contents input 0 (L.patternWidth + L.childWidth +
        j.val)) slot bit
    change L.queryTensor.circuit.eval (signTensorPayloadInputs _ _) i = _ at hValue
    rw [hValue]
    have hBit : bit.val = 0 := rfl
    rw [ite_eq_left hBit, recoveryTensorPresent, dite_eq_left h]
    change (L.seed.contents input 0 (L.patternWidth + (pair.1.val * (L.queryBits + 1) + 0)) &&
      L.seed.contents input 0 (L.patternWidth + L.childWidth + (pair.2.val * (L.queryBits +
        1) + 0))) =
      decide (pair.1.val < l ∧ pair.2.val < r)
    have hLeft := (hL.matrixInput L _ _ _ _ rfl rfl).queryActive pair.1.val pair.1.isLt
    have hRight := (hR.matrixInput L _ _ _ _ rfl rfl).queryActive pair.2.val pair.2.isLt
    change L.seed.contents input 0 (0 + L.patternWidth + pair.1.val * (L.queryBits + 1))
      = _ at hLeft
    change L.seed.contents input 0 (L.childWidth + L.patternWidth + pair.2.val * (L.queryBits + 1))
      = _ at hRight
    simp only [Nat.add_zero, Nat.zero_add] at hLeft hRight ⊢
    rw [Nat.add_comm L.childWidth L.patternWidth] at hRight
    rw [hLeft, hRight]
    by_cases hl : pair.1.val < l <;> by_cases hr : pair.2.val < r <;> simp [hl, hr]
  · rw [recoveryTensorActive, ite_eq_right h, recoveryTensorPresent, dite_eq_right h]
    exact recoveryTensorQueryFrame_sentinel L k input

end RelativizedClasses
