import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.ProductSums

/-! # Fixed-radix wiring of the factors in a modular arithmetic bank -/

namespace RelativizedClasses

open Complexity
open scoped BigOperators

/-- The low word of each multiplication block loads one factor. -/
theorem wordProductBankInputs_bit {q t : ℕ} (values : ℕ → ZMod (2 ^ (2 ^ q)))
    (j : Fin (2 ^ t)) (k : Fin (productSchedule q).width) :
    wordProductBankInputs values ⟨j.val * (productSchedule q).width + k.val, block_address_lt j k⟩ =
      if h : k.val < 2 ^ q then modularBit (values j.val) ⟨k.val, h⟩ else false := by
  simp only [wordProductBankInputs, LayerSchedule.packBlocks, block_address_div j k,
    block_address_mod j k]
  by_cases hk : k.val < 2 ^ q
  · have h : k.val < (productSchedule q).literalCount := by change k.val < 2 * 2 ^ q; omega
    rw [dite_eq_left h, dite_eq_left hk]
    simp only [binaryWordInputs, carryInputs, Fin.val_cast, dite_eq_left hk]
  · rw [dite_eq_right hk]
    by_cases h : k.val < (productSchedule q).literalCount
    · rw [dite_eq_left h]
      simp only [binaryWordInputs, carryInputs, Fin.val_cast, dite_eq_right hk, modularBit,
        ZMod.val_zero, Nat.zero_testBit]
    · rw [dite_eq_right h]

/-- Decode the output, summand, factor and bit of one packed operand route. -/
def wordProductFactorRoute (q : ℕ) (factor : ℕ → ℕ → ℕ → ℕ → AddressedGate)
    (wire : ℕ) : AddressedGate :=
  let bank := (wordProductBank q q).width
  let width := (productSchedule q).width
  let slot := wire / bank
  let inside := wire % bank
  let bit := inside % width
  if bit < 2 ^ q then factor (slot / (2 ^ q)) (slot % (2 ^ q)) (inside / width) bit
  else .constant false

private theorem wordProductFactorRoute_pack {source : LayerSchedule} {q : ℕ}
    {factor : ℕ → ℕ → ℕ → ℕ → AddressedGate} (input : Fin source.literalCount → Bool)
    (values : ℕ → ℕ → ℕ → ZMod (2 ^ (2 ^ q)))
    (hfactor : ∀ (o term j bit : Fin (2 ^ q)), (factor o.val term.val j.val bit.val).eval
      (source.contents input source.depth) = modularBit (values o.val term.val j.val) bit) :
    (fun w : Fin ((wordProductBank q q).replicate (2 ^ q * 2 ^ q)).literalCount =>
      (wordProductFactorRoute q factor w.val).eval (source.contents input source.depth)) =
      (wordProductBank q q).packBlocks (fun i =>
        wordProductBankInputs (values (i.val / (2 ^ q)) (i.val % (2 ^ q)))) := by
  funext wire
  obtain ⟨slot, inside, h⟩ := exists_block_address wire
  obtain ⟨o, term, hs⟩ := exists_block_address (show Fin (2 ^ q * 2 ^ q) from slot)
  obtain ⟨j, k, hi⟩ := exists_block_address (show Fin (2 ^ q * (productSchedule q).width)
    from inside)
  let localWire : Fin (wordProductBank q q).width :=
    ⟨j.val * (productSchedule q).width + k.val, block_address_lt j k⟩
  have he : inside = localWire := Fin.ext hi
  have hs₀ : slot.val / (2 ^ q) = o.val := by rw [hs]; exact block_address_div o term
  have hs₁ : slot.val % (2 ^ q) = term.val := by rw [hs]; exact block_address_mod o term
  simp only [wordProductFactorRoute, LayerSchedule.packBlocks, h, block_address_div slot inside,
    block_address_mod slot inside, dite_eq_left inside.isLt, hs₀, hs₁]
  change (if inside.val % (productSchedule q).width < 2 ^ q then
    factor o.val term.val (inside.val / (productSchedule q).width)
      (inside.val % (productSchedule q).width) else AddressedGate.constant false).eval
        (source.contents input source.depth) = wordProductBankInputs (values o.val term.val) inside
  rw [he]
  have hd : localWire.val / (productSchedule q).width = j.val := block_address_div j k
  have hm : localWire.val % (productSchedule q).width = k.val := block_address_mod j k
  rw [hd, hm]
  change _ = wordProductBankInputs (values o.val term.val) ⟨_, block_address_lt j k⟩
  rw [wordProductBankInputs_bit]
  by_cases hk : k.val < 2 ^ q
  · rw [ite_eq_left hk, dite_eq_left hk]
    exact hfactor o term j ⟨k.val, hk⟩
  · rw [ite_eq_right hk, dite_eq_right hk, AddressedGate.eval]

/-- The output words are the sums of the products of the designated factors. -/
theorem wordProductSums_routedContents {source : LayerSchedule} {q : ℕ}
    {factor : ℕ → ℕ → ℕ → ℕ → AddressedGate} (input : Fin source.literalCount → Bool)
    (values : ℕ → ℕ → ℕ → ZMod (2 ^ (2 ^ q)))
    (hfactor : ∀ (o term j bit : Fin (2 ^ q)), (factor o.val term.val j.val bit.val).eval
      (source.contents input source.depth) = modularBit (values o.val term.val j.val) bit)
    (o bit : Fin (2 ^ q)) :
    let S := wordProductSums source q (wordProductFactorRoute q factor)
    S.contents input S.depth (o.val * (wordSumSchedule q).width + bit.val) =
      modularBit (∑ term : Fin (2 ^ q), ∏ j ∈ Finset.range (2 ^ q), values o.val term.val
        j) bit := by
  intro S
  dsimp only [S]
  rw [wordProductSums_contents input _ (wordProductFactorRoute_pack input values hfactor)]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  change (∏ k ∈ Finset.range (2 ^ q), values ((o.val * 2 ^ q + j.val) / (2 ^ q))
    ((o.val * 2 ^ q + j.val) % (2 ^ q)) k) = _
  rw [block_address_div o j, block_address_mod o j]

/-- All four factor indices are obtained by compact address arithmetic. -/
theorem wordProductFactorDirectory {q : List Bool → ℕ} (hq : UnaryFn q)
    {factor : List Bool → ℕ → ℕ → ℕ → ℕ → AddressedGate}
    (hf : ∀ {shape : List Bool → List Bool} {o term j bit : List Bool → ℕ},
      shape ∈ FP → DirectoryNat o → DirectoryNat term → DirectoryNat j → DirectoryNat bit →
      DirectoryGate (fun x => factor (shape x) (o x) (term x) (j x) (bit x))) :
    DirectoryRouter (fun shape _ wire => wordProductFactorRoute (q shape) (factor shape) wire) := by
  intro shape layer wire hs _ hw
  let n := (DirectoryNat.twoPow hq).comp hs
  let W := (wordProductBankDirectory hq hq).width.comp hs
  let P := (productDirectory hq).width.comp hs
  let slot := hw.div W
  let inside := hw.mod W
  let bit := inside.mod P
  exact .branch (bit.lt n) (hf hs (slot.div n) (slot.mod n) (inside.div P) bit)
    (DirectoryGate.constant false)

end RelativizedClasses
