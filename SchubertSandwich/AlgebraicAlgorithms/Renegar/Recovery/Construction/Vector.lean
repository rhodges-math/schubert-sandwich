import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Power
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.MergeNetwork.TensorEncoding

/-! # Stable sign and exponent rows in ascending coordinate order -/

namespace RelativizedClasses

open PolynomialSystems

/-- Each coordinate occupies two consecutive bits. -/
def recoveryVectorCode {A : Type*} {k : ℕ} (code : A → Fin 2 → Bool) (v : Fin k → A)
    (b : Fin (k * 2)) : Bool :=
  code (v ⟨b.val / 2, (Nat.div_lt_iff_lt_mul (by decide)).mpr b.isLt⟩) ⟨b.val % 2, Nat.mod_lt _
    (by decide)⟩

/-- The bit at a coordinate's two-bit block address is that coordinate's encoded bit. -/
theorem recoveryVectorCode_at {A : Type*} {k : ℕ} (code : A → Fin 2 → Bool)
    (v : Fin k → A) (j : Fin k) (b : Fin 2) :
    recoveryVectorCode code v ⟨j.val * 2 + b.val, block_address_lt j b⟩ = code (v j) b := by
  simp only [recoveryVectorCode, block_address_div j b, block_address_mod j b]

/-- Specify the exact active sign and exponent records of a child packet and the false bits outside
them. -/
structure RecoveryChildPacked {n k : ℕ} (read : ℕ → Bool) (start capacity : ℕ)
    (p : Fin n → Fin k → SignType) (e : Fin n → Fin k → Fin 3) : Prop where
  pattern (row : Fin capacity) (b : Fin (k * 2 + 1)) :
    read (start + row.val * (k * 2 + 1) + b.val) =
      if h : row.val < n then signMergeActivePayload (recoveryVectorCode recoverySignCode)
        (p ⟨row.val, h⟩) b
      else false
  query (row : Fin capacity) (b : Fin (k * 2 + 1)) :
    read (start + capacity * (k * 2 + 1) + row.val * (k * 2 + 1) + b.val) =
      if h : row.val < n then signMergeActivePayload (recoveryVectorCode recoveryExponentCode)
        (e ⟨row.val, h⟩) b
      else false

/-- A whole packet maintains its exact meaning at any linearly shifted address. -/
theorem RecoveryChildPacked.shift {n k capacity start target : ℕ} {read other : ℕ → Bool}
    {p : Fin n → Fin k → SignType} {e : Fin n → Fin k → Fin 3}
    (h : RecoveryChildPacked read start capacity p e)
    (hCopy : ∀ j : Fin (capacity * (k * 2 + 1) + capacity * (k * 2 + 1)),
      other (target + j.val) = read (start + j.val)) :
    RecoveryChildPacked other target capacity p e := by
  constructor
  · intro r b
    let j : Fin (capacity * (k * 2 + 1) + capacity * (k * 2 + 1)) :=
      ⟨r.val * (k * 2 + 1) + b.val, (block_address_lt r b).trans_le (Nat.le_add_right _ _)⟩
    have hAddr := hCopy j
    simp only [j, ← Nat.add_assoc] at hAddr
    exact hAddr.trans (h.pattern r b)
  · intro r b
    let j : Fin (capacity * (k * 2 + 1) + capacity * (k * 2 + 1)) :=
      ⟨capacity * (k * 2 + 1) + (r.val * (k * 2 + 1) + b.val),
        Nat.add_lt_add_left (block_address_lt r b) _⟩
    have hAddr := hCopy j
    simp only [j, ← Nat.add_assoc] at hAddr
    exact hAddr.trans (h.query r b)

end RelativizedClasses
