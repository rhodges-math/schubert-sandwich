import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Product.CircuitCorrect

/-! # Two product blocks for one modular exponentiation round -/

namespace RelativizedClasses

/-- The bit representation of the multiplicative identity. -/
theorem modularBit_one {q : ℕ} (i : Fin (2 ^ q)) :
    modularBit (1 : ZMod (2 ^ (2 ^ q))) i = decide (i.val = 0) := by
  have h : (2 : ℕ) ^ (2 ^ q) ≠ 1 :=
    (Nat.one_lt_pow (Nat.two_pow_pos q).ne' (by decide : 1 < (2 : ℕ))).ne'
  unfold modularBit
  rw [ZMod.val_one'' h]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero]

/-- Put the accumulator one in the first block and the current power in the
second block. -/
def powerSeedGate (q wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  let width := (productSchedule q).width
  let b := wire / width
  let i := wire % width
  if i < n then
    if b = 0 then .constant (decide (i = 0)) else .copy i
  else .constant false

/-- The first product multiplies the accumulator by the current power or
one, and the second squares the current power. -/
def powerRewireGate (q exponent round wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  let width := (productSchedule q).width
  let b := wire / width
  let i := wire % width
  if i < n then .copy (b * width + i)
  else if i < 2 * n then
    if b = 0 ∧ !exponent.testBit round then .constant (decide (i = n))
    else .copy (width + (i - n))
  else .constant false

/-- Packed modular inputs for the two simultaneous products. -/
def powerRoundInputs {q : ℕ} (exponent round : ℕ)
    (acc base : ZMod (2 ^ (2 ^ q))) (b : Fin 2) :
    Fin (productSchedule q).literalCount → Bool :=
  if b.val = 0 then
    carryInputs (modularBit acc) (modularBit (if exponent.testBit round then base else 1))
  else carryInputs (modularBit base) (modularBit base)

/-- The rewire presents exactly the two packed multiplication inputs. -/
theorem powerRewireGate_eval {q exponent round : ℕ}
    (acc base : ZMod (2 ^ (2 ^ q))) (read : ℕ → Bool)
    (hacc : ∀ i : Fin (2 ^ q), read i.val = modularBit acc i)
    (hbase : ∀ i : Fin (2 ^ q), read ((productSchedule q).width + i.val) = modularBit base i)
    (wire : Fin (2 * (productSchedule q).width)) :
    (powerRewireGate q exponent round wire.val).eval read =
      (productSchedule q).packBlocks (powerRoundInputs exponent round acc base) wire := by
  let n := 2 ^ q
  let P := productSchedule q
  let w := P.width
  have hn : 0 < n := Nat.two_pow_pos _
  have hw : 0 < w := hn.trans_le (by
    have h := P.literalCount_le
    change 2 * n ≤ w at h
    omega)
  let block := wire.val / w
  let bit := wire.val % w
  have hblock : block < 2 := (Nat.div_lt_iff_lt_mul hw).mpr wire.isLt
  change ((if bit < n then .copy (block * w + bit)
    else if bit < 2 * n then
      if block = 0 ∧ !exponent.testBit round then .constant (decide (bit = n))
      else .copy (w + (bit - n))
    else .constant false) : AddressedGate).eval read =
    if hb : bit < 2 * n then powerRoundInputs exponent round acc base ⟨block, hblock⟩ ⟨bit,
      hb⟩ else false
  by_cases hb : bit < 2 * n
  · rw [dite_eq_left hb]
    unfold powerRoundInputs
    change _ = (if block = 0 then carryInputs (modularBit acc)
      (modularBit (if exponent.testBit round then base else 1))
      else carryInputs (modularBit base) (modularBit base)) ⟨bit, hb⟩
    by_cases h₀ : block = 0
    · rw [ite_eq_left h₀]
      by_cases hbit : bit < n
      · rw [ite_eq_left hbit, AddressedGate.eval, h₀, zero_mul, zero_add,
          carryInputs, dite_eq_left (show bit < 2 ^ q from hbit)]
        exact hacc ⟨bit, hbit⟩
      · rw [ite_eq_right hbit, ite_eq_left hb, carryInputs,
          dite_eq_right (show ¬ bit < 2 ^ q from hbit)]
        have hi : bit - n < n := by omega
        have he : (bit - n = 0) ↔ bit = n := by omega
        cases exponent.testBit round
        · simp [h₀, AddressedGate.eval, modularBit_one]
          exact he.symm
        · simpa [AddressedGate.eval] using hbase ⟨bit - n, hi⟩
    · rw [ite_eq_right h₀]
      by_cases hbit : bit < n
      · have h₁ : block = 1 := (Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ
        hblock)).resolve_left h₀
        rw [ite_eq_left hbit, AddressedGate.eval, h₁, one_mul,
          carryInputs, dite_eq_left (show bit < 2 ^ q from hbit)]
        exact hbase ⟨bit, hbit⟩
      · rw [ite_eq_right hbit, ite_eq_left hb, ite_eq_right (fun h => h₀ h.1), AddressedGate.eval,
          carryInputs, dite_eq_right (show ¬ bit < 2 ^ q from hbit)]
        exact hbase ⟨bit - n, by omega⟩
  · have hbit : ¬bit < n := by omega
    simp [hb, hbit, AddressedGate.eval]

/-- Each round consists of a rewire followed by the two independent products. -/
def powerRoundGate (q exponent step wire : ℕ) : AddressedGate :=
  let P := productSchedule q
  let period := P.depth + 1
  let offset := step % period
  if offset = 0 then powerRewireGate q exponent (step / period) wire
  else (P.replicate 2).gate (offset - 1) wire

/-- Accumulator and current power occupy two multiplication register blocks. -/
abbrev powerSchedule (q exponent rounds : ℕ) : LayerSchedule where
  width := 2 * (productSchedule q).width
  depth := 1 + rounds * ((productSchedule q).depth + 1)
  literalCount := 2 ^ q
  resultCount := 2 ^ q
  literalCount_le := by
    have h := (productSchedule q).literalCount_le
    change 2 * 2 ^ q ≤ (productSchedule q).width at h
    omega
  resultCount_le := by
    have h := (productSchedule q).literalCount_le
    change 2 * 2 ^ q ≤ (productSchedule q).width at h
    omega
  gate step wire := if step = 0 then powerSeedGate q wire else powerRoundGate q exponent
    (step - 1) wire

/-- Two product blocks and one rewire per exponent bit suffice. -/
theorem powerSchedule_width_le (q exponent rounds : ℕ) :
    (powerSchedule q exponent rounds).width ≤ 2 ^ (3 * q + 5) := by
  change 2 * (productSchedule q).width ≤ _
  calc
    _ ≤ 2 * 2 ^ (3 * q + 4) := Nat.mul_le_mul_left _ (productSchedule_width_le q)
    _ = _ := by rw [← Nat.pow_succ']

/-- Seed depth is one, then each exponent bit uses one rewire and one product depth. -/
theorem powerSchedule_depth (q exponent rounds : ℕ) :
    (powerSchedule q exponent rounds).depth = 1 + rounds * (2 + q * (2 * q + 9)) := by
  change 1 + rounds * ((productSchedule q).depth + 1) = _
  rw [productSchedule_depth]
  congr 2
  omega

end RelativizedClasses
