import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Merge.Core
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Construction.Vector

/-! # The row payload uses the common ascending coordinate order -/

namespace RelativizedClasses

open PolynomialSystems

/-- The two zero padding flags can be read as a negative sign and a zero exponent. -/
theorem RecoveryChildPacked.matrixInput {n k : ℕ} (L : SignMergePairLayout) (read : ℕ → Bool)
    (start : ℕ) (p : Fin n → Fin (2 ^ k) → SignType) (e : Fin n → Fin (2 ^ k) → Fin 3)
    (hp : L.patternBits = 2 ^ k * 2) (he : L.queryBits = 2 ^ k * 2)
    (packed : RecoveryChildPacked read start L.slots p e) :
    RecoveryMatrixReads (recoveryChildFields L start) L.slots read p e := by
  constructor
  · intro row hr
    have h := packed.pattern ⟨row, hr⟩ ⟨0, by omega⟩
    change read (start + row * (2 ^ k * 2 + 1) + 0) = _ at h
    change read (start + row * (L.patternBits + 1)) = _
    rw [hp]
    by_cases ha : row < n <;> simpa [ha, signMergeActivePayload] using h
  · intro row hr
    have h := packed.query ⟨row, hr⟩ ⟨0, by omega⟩
    change read (start + L.slots * (2 ^ k * 2 + 1) + row * (2 ^ k * 2 + 1) + 0) = _ at h
    change read (start + L.slots * (L.patternBits + 1) + row * (L.queryBits + 1)) = _
    rw [hp, he]
    by_cases ha : row < n <;> simpa [ha, signMergeActivePayload] using h
  · intro row hr j b
    let bit : Fin (2 ^ k * 2 + 1) := ⟨1 + 2 * j.val + b.val, by
      have hb := block_address_lt j b
      rw [Nat.mul_comm j.val 2] at hb
      omega⟩
    have h := packed.pattern ⟨row, hr⟩ bit
    change read (start + row * (2 ^ k * 2 + 1) + bit.val) = _ at h
    change read (start + row * (L.patternBits + 1) + (1 + 2 * j.val + b.val)) = _
    rw [hp, h]
    unfold recoveryPaddedPattern
    by_cases ha : row < n
    · rw [dite_eq_left ha, dite_eq_left ha, signMergeActivePayload, dite_eq_right (by
        dsimp only [bit]
        omega)]
      have hAddr : bit.val - 1 = j.val * 2 + b.val := by dsimp only [bit]; omega
      rw [show (⟨bit.val - 1, _⟩ : Fin (2 ^ k * 2)) = ⟨j.val * 2 + b.val, block_address_lt j b⟩
        from Fin.ext hAddr]
      exact recoveryVectorCode_at _ _ j b
    · simp [ha, recoverySignCode]
  · intro row hr j b
    let bit : Fin (2 ^ k * 2 + 1) := ⟨1 + 2 * j.val + b.val, by
      have hb := block_address_lt j b
      rw [Nat.mul_comm j.val 2] at hb
      omega⟩
    have h := packed.query ⟨row, hr⟩ bit
    change read (start + L.slots * (2 ^ k * 2 + 1) + row * (2 ^ k * 2 + 1) + bit.val) = _ at h
    change read (start + L.slots * (L.patternBits + 1) + row * (L.queryBits + 1) + (1 + 2 *
      j.val + b.val)) = _
    rw [hp, he, h]
    unfold recoveryPaddedPower
    by_cases ha : row < n
    · rw [dite_eq_left ha, dite_eq_left ha, signMergeActivePayload, dite_eq_right (by
        dsimp only [bit]
        omega)]
      have hAddr : bit.val - 1 = j.val * 2 + b.val := by dsimp only [bit]; omega
      rw [show (⟨bit.val - 1, _⟩ : Fin (2 ^ k * 2)) = ⟨j.val * 2 + b.val, block_address_lt j b⟩
        from Fin.ext hAddr]
      exact recoveryVectorCode_at _ _ j b
    · simp [ha, recoveryExponentCode]

end RelativizedClasses
