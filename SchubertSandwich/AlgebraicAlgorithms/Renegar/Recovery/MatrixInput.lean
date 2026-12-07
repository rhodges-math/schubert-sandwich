import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Matrix

/-! # The child matrix grid reads the two padded payloads exactly -/

namespace RelativizedClasses

open PolynomialSystems Matrix

/-- Read the sign pattern of a valid column and use the all-negative vector on padding. -/
def recoveryPaddedPattern {n k : ℕ} (p : Fin n → Fin (2 ^ k) → SignType) (col : ℕ) :
    Fin (2 ^ k) → SignType :=
  if h : col < n then p ⟨col, h⟩ else fun _ => .neg

/-- Read the exponent vector of an active query row and use the all-zero vector on padding. -/
def recoveryPaddedPower {n k : ℕ} (e : Fin n → Fin (2 ^ k) → Fin 3) (row : ℕ) :
    Fin (2 ^ k) → Fin 3 :=
  if h : row < n then e ⟨row, h⟩ else fun _ => 0

/-- Specify the activity flags and encoded signs and exponents in the padded recovery matrix
input. -/
structure RecoveryMatrixReads {n k : ℕ} (E : RecoveryMatrixFields) (capacity : ℕ)
    (read : ℕ → Bool) (p : Fin n → Fin (2 ^ k) → SignType) (e : Fin n → Fin (2 ^ k) → Fin
      3) : Prop where
  patternActive : ∀ row < capacity, read (E.patternActive row) = decide (row < n)
  queryActive : ∀ row < capacity, read (E.queryActive row) = decide (row < n)
  patternBit : ∀ row < capacity, ∀ (j : Fin (2 ^ k)) (b : Fin 2),
    read (E.signBit row j.val b.val) = recoverySignCode (recoveryPaddedPattern p row j) b
  queryBit : ∀ row < capacity, ∀ (j : Fin (2 ^ k)) (b : Fin 2),
    read (E.powerBit row j.val b.val) = recoveryExponentCode (recoveryPaddedPower e row j) b

private theorem recoveryEntryBits_character {k : ℕ}
    (p : Fin (2 ^ k) → SignType) (e : Fin (2 ^ k) → Fin 3) (pa ea diag : Bool)
    (coord : Fin (2 ^ k)) (b : Fin 4) :
    recoveryEntryBits p e pa ea diag ⟨coord.val * 4 + b.val, (block_address_lt coord b).trans_le
      (Nat.le_add_right _ _)⟩ =
      carryInputs (recoverySignCode (p coord)) (recoveryExponentCode (e coord)) b := by
  unfold recoveryEntryBits
  rw [dite_eq_left (block_address_lt coord b)]
  exact (recoveryPowerSchedule.packBlocks_at _ coord b).trans (dite_eq_left b.isLt)

/-- With valid input fields, a cell's route supplies its expected character calculation and padding
flags. -/
theorem recoveryMatrixArgument_exact {n q k capacity : ℕ}
    (hCap : n ≤ capacity) (E : RecoveryMatrixFields) (read : ℕ → Bool)
    (p : Fin n → Fin (2 ^ k) → SignType) (e : Fin n → Fin (2 ^ k) → Fin 3)
    (h : RecoveryMatrixReads E capacity read p e)
    (row col : Fin (2 ^ q)) (b : Fin (recoveryEntrySchedule k).width) :
    let C := recoveryEntrySchedule k
    let cell := matrixCell row col
    let words := recoveryEntryBits (recoveryPaddedPattern p col.val) (recoveryPaddedPower e row.val)
      (decide (col.val < n)) (decide (row.val < n)) (decide (row = col))
    (recoveryMatrixArgument q k capacity E (cell.val * C.width + b.val)).eval read =
      if hb : b.val < C.literalCount then words ⟨b.val, hb⟩ else false := by
  intro C cell words
  have hRow : cell.val / 2 ^ q = row.val := block_address_div row col
  have hCol : cell.val % 2 ^ q = col.val := block_address_mod row col
  have hw : (recoveryCharacterSchedule k).literalCount + 3 = C.literalCount := rfl
  let w := (recoveryCharacterSchedule k).literalCount
  unfold recoveryMatrixArgument
  dsimp only
  rw [block_address_div cell b, block_address_mod cell b, hRow, hCol]
  by_cases hb : b.val < w
  · rw [ite_eq_left hb, dite_eq_left (by omega : b.val < C.literalCount)]
    let coord : Fin (2 ^ k) := ⟨b.val / 4, (Nat.div_lt_iff_lt_mul (by decide)).mpr hb⟩
    let bit : Fin 4 := ⟨b.val % 4, Nat.mod_lt _ (by decide)⟩
    have hd : b.val = coord.val * 4 + bit.val := by dsimp only [coord, bit]; omega
    change _ = recoveryEntryBits _ _ _ _ _ ⟨b.val, _⟩
    rw [show (⟨b.val, _⟩ : Fin C.literalCount) = ⟨coord.val * 4 + bit.val, by
      rw [← hd]; omega⟩ from Fin.ext hd, recoveryEntryBits_character]
    unfold carryInputs
    by_cases hBit : bit.val < 2
    · rw [ite_eq_left hBit, dite_eq_left hBit]
      by_cases hCol' : col.val < capacity
      · rw [ite_eq_left hCol', AddressedGate.eval]
        exact h.patternBit _ hCol' coord ⟨bit.val, hBit⟩
      · rw [ite_eq_right hCol', AddressedGate.eval]
        have hCol'' : ¬ col.val < n := fun hlt => hCol' (hlt.trans_le hCap)
        simp [recoveryPaddedPattern, hCol'', recoverySignCode]
    · rw [ite_eq_right hBit, dite_eq_right hBit]
      by_cases hRow' : row.val < capacity
      · rw [ite_eq_left hRow', AddressedGate.eval]
        exact h.queryBit _ hRow' coord ⟨bit.val - 2, by have := bit.isLt; omega⟩
      · rw [ite_eq_right hRow', AddressedGate.eval]
        have hRow'' : ¬ row.val < n := fun hlt => hRow' (hlt.trans_le hCap)
        simp [recoveryPaddedPower, hRow'', recoveryExponentCode]
  · rw [ite_eq_right hb]
    by_cases h0 : b.val = w
    · have hLt : b.val < C.literalCount := by change b.val < w + 3; omega
      rw [ite_eq_left h0, dite_eq_left hLt]
      have hWord : words ⟨b.val, hLt⟩ = decide (col.val < n) := by
        exact (dite_eq_right hb).trans (ite_eq_left h0)
      rw [hWord]
      by_cases hc : col.val < capacity
      · rw [ite_eq_left hc, AddressedGate.eval]
        exact h.patternActive _ hc
      · rw [ite_eq_right hc, AddressedGate.eval, decide_eq_false (fun hlt => hc
        (hlt.trans_le hCap))]
    · rw [ite_eq_right h0]
      by_cases h1 : b.val = w + 1
      · have hLt : b.val < C.literalCount := by change b.val < w + 3; omega
        rw [ite_eq_left h1, dite_eq_left hLt]
        have hWord : words ⟨b.val, hLt⟩ = decide (row.val < n) := by
          exact (dite_eq_right hb).trans ((ite_eq_right h0).trans (ite_eq_left h1))
        rw [hWord]
        by_cases hr : row.val < capacity
        · rw [ite_eq_left hr, AddressedGate.eval]
          exact h.queryActive _ hr
        · rw [ite_eq_right hr, AddressedGate.eval, decide_eq_false (fun hlt => hr
          (hlt.trans_le hCap))]
      · rw [ite_eq_right h1]
        by_cases h2 : b.val = w + 2
        · have hLt : b.val < C.literalCount := by change b.val < w + 3; omega
          rw [ite_eq_left h2, AddressedGate.eval, dite_eq_left hLt]
          have hWord : words ⟨b.val, hLt⟩ = decide (row = col) := by
            exact (dite_eq_right hb).trans ((ite_eq_right h0).trans (ite_eq_right h1))
          rw [hWord]
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]
          exact Fin.ext_iff.symm
        · rw [ite_eq_right h2, dite_eq_right (by omega : ¬ b.val < C.literalCount)]
          rfl

end RelativizedClasses
