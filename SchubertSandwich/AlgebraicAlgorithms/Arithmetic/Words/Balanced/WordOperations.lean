import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Product.CircuitCorrect

/-! # Balanced reduction of a fixed bank of binary-word operations -/

namespace RelativizedClasses

/-- Route sibling words into the two operand positions of each block. -/
def balancedWordRewireGate (wordSize blocks width wire : ℕ) : AddressedGate :=
  let b := wire / width
  let i := wire % width
  if i < wordSize then .copy ((2 * b) % blocks * width + i)
  else if i < 2 * wordSize then
    .copy ((2 * b + 1) % blocks * width + (i - wordSize))
  else .constant false

/-- Each period starts with an operand routing layer and then runs every block. -/
def balancedWordGate (wordSize blocks : ℕ) (s : LayerSchedule) (step wire : ℕ) :
    AddressedGate :=
  let bank := s.replicate blocks
  let offset := step % (bank.depth + 1)
  if offset = 0 then balancedWordRewireGate wordSize blocks s.width wire
  else bank.gate (offset - 1) wire

/-- Add the reduction rounds to a bank whose prefixes contain fixed-length bit strings. -/
abbrev balancedBitTail (bits t : ℕ) (s seed : LayerSchedule)
    (hresult : s.resultCount = bits) (hwidth : seed.width = 2 ^ t * s.width) :
    LayerSchedule :=
  seed.append (t * (s.depth + 1)) bits
    (by rw [hwidth, ← hresult]
        exact s.resultCount_le.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos t)))
    (balancedWordGate bits (2 ^ t) s)

/-- Add the reduction rounds to a bank whose prefixes contain the starting words. -/
abbrev balancedWordTail (q t : ℕ) (s seed : LayerSchedule)
    (hresult : s.resultCount = 2 ^ q) (hwidth : seed.width = 2 ^ t * s.width) :
    LayerSchedule := balancedBitTail (2 ^ q) t s seed hresult hwidth

/-- Concatenate the bits of two operands to match a binary schedule's input. -/
def binaryBitInputs {bits : ℕ} {s : LayerSchedule} (hlit : s.literalCount = 2 * bits)
    (x y : Fin bits → Bool) : Fin s.literalCount → Bool :=
  fun i => carryInputs x y (Fin.cast hlit i)

/-- The two fixed-width operand prefixes are concatenated in the literals. -/
def binaryWordInputs {q : ℕ} {s : LayerSchedule} (hlit : s.literalCount = 2 * 2 ^ q)
    (x y : ZMod (2 ^ (2 ^ q))) : Fin s.literalCount → Bool :=
  fun i => carryInputs (modularBit x) (modularBit y) (Fin.cast hlit i)

/-- Routing produces exactly the packed neighboring words at a round boundary. -/
theorem balancedBitTail_rewire {bits t r : ℕ} (hr : r < t) (hbits : 0 < bits)
    (s seed : LayerSchedule) (hlit : s.literalCount = 2 * bits) (hresult : s.resultCount = bits)
    (hwidth : seed.width = 2 ^ t * s.width) (input : Fin seed.literalCount → Bool)
    (values : Fin (2 ^ t) → Fin bits → Bool)
    (hvalues : ∀ (b : Fin (2 ^ t)) (i : Fin bits),
      (balancedBitTail bits t s seed hresult hwidth).contents input
        (seed.depth + r * (s.depth + 1)) (b.val * s.width + i.val) = values b i) :
    let args := fun b =>
      binaryBitInputs hlit (values (productLeftBlock b)) (values (productRightBlock b))
    (balancedBitTail bits t s seed hresult hwidth).contents input
      (seed.depth + r * (s.depth + 1) + 1) =
      (s.replicate (2 ^ t)).contents (s.packBlocks args) 0 := by
  let S := balancedBitTail bits t s seed hresult hwidth
  let n := 2 ^ t
  let m := bits
  let period := s.depth + 1
  let args := fun (b : Fin n) =>
    binaryBitInputs hlit (values (productLeftBlock b)) (values (productRightBlock b))
  change S.contents input (seed.depth + r * period + 1) = (s.replicate n).contents
    (s.packBlocks args) 0
  have hperiod : 0 < period := Nat.zero_lt_succ _
  have hround : r * period < t * period := Nat.mul_lt_mul_of_pos_right hr hperiod
  funext wire
  by_cases hw : wire < n * s.width
  · have hw' : wire < seed.width := by rwa [hwidth]
    have hnext := seed.contents_append_next (t * period) m S.resultCount_le
      (balancedWordGate m n s) input hround hw'
    change S.contents input (seed.depth + r * period + 1) wire = _ at hnext
    rw [hnext]
    have hgate : balancedWordGate m n s (r * period) wire =
        balancedWordRewireGate m n s.width wire := by simp [balancedWordGate, period]
    rw [hgate, LayerSchedule.contents, dite_eq_left hw]
    have hp : 0 < s.width := (hbits.trans_le
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))).trans_le (hlit ▸ s.literalCount_le)
    let b : Fin n := ⟨wire / s.width, (Nat.div_lt_iff_lt_mul hp).mpr hw⟩
    let k := wire % s.width
    change (if k < m then AddressedGate.copy ((2 * b.val) % n * s.width + k)
        else if k < 2 * m then .copy ((2 * b.val + 1) % n * s.width + (k - m)) else .constant
          false).eval
      (S.contents input (seed.depth + r * period)) = _
    change _ = if h : k < s.literalCount then args b ⟨k, h⟩ else false
    by_cases hk : k < m
    · have hk₂ : k < s.literalCount := by rw [hlit]; omega
      rw [ite_eq_left hk, dite_eq_left hk₂, AddressedGate.eval]
      have he : args b ⟨k, hk₂⟩ = values (productLeftBlock b) ⟨k, hk⟩ := by
        simp only [args, binaryBitInputs, carryInputs, Fin.val_cast, dite_eq_left (show k <
          bits from hk)]
      rw [he]
      exact hvalues (productLeftBlock b) ⟨k, hk⟩
    · rw [ite_eq_right hk]
      by_cases hk₂ : k < 2 * m
      · have hkk : k - m < m := by omega
        rw [ite_eq_left hk₂, dite_eq_left (by rwa [hlit] : k < s.literalCount), AddressedGate.eval]
        have he : args b ⟨k, by rwa [hlit]⟩ =
            values (productRightBlock b) ⟨k - m, hkk⟩ := by
          simp only [args, binaryBitInputs, carryInputs, Fin.val_cast, dite_eq_right (show ¬ k
            < bits from hk)]
          rfl
        rw [he]
        exact hvalues (productRightBlock b) ⟨k - m, hkk⟩
      · rw [ite_eq_right hk₂, dite_eq_right (by rwa [hlit] : ¬ k < s.literalCount)]
        rfl
  · have hs : ¬ wire < S.width := by change ¬ wire < seed.width; rwa [hwidth]
    simp [LayerSchedule.contents, hs, hw]

end RelativizedClasses
