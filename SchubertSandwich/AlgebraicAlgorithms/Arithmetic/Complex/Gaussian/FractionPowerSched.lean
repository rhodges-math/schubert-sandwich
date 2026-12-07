import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.FractionMonoid
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Product.Bank
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.FractionDirectory

/-! # A power of one Gaussian fraction from a balanced product of copies -/

namespace RelativizedClasses

open Complexity PolynomialSystems
open scoped PolynomialSystems.GaussianFraction

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- A single unit fraction has two nonzero bits, in the real and denominator words. -/
def oneFractionBit (q i : ℕ) : Bool := decide (i = 0 ∨ i = 2 * 2 ^ q)

private theorem gaussianFractionRecordBits_one {q : ℕ} (i : Fin (3 * 2 ^ q)) :
    gaussianFractionRecordBits (1 : GaussianFraction) i = oneFractionBit q i.val := by
  obtain ⟨row, bit, he⟩ := exists_block_address i
  have hi : i = ⟨row.val * 2 ^ q + bit.val, block_address_lt row bit⟩ := Fin.ext he
  rw [hi, gaussianFractionRecordBits_at]
  have hw := bit.isLt
  have eq : ∀ j : ℕ, j < 2 ^ q → j ≠ 2 * 2 ^ q := by intro j hj; omega
  fin_cases row
  · change modularBit (↑(1 : ℤ) : Word q) bit = oneFractionBit q (0 * 2 ^ q + bit.val)
    simp [oneFractionBit, modularBit_one, eq _ hw]
  · change modularBit (↑(0 : ℤ) : Word q) bit = oneFractionBit q (1 * 2 ^ q + bit.val)
    have h : 2 ^ q + bit.val ≠ 2 * 2 ^ q := by omega
    simp [oneFractionBit, modularBit, h]
  · change modularBit (↑(1 : ℤ) : Word q) bit = oneFractionBit q (2 * 2 ^ q + bit.val)
    simp [oneFractionBit, modularBit_one]

/-- Each active block reads the source prefix, and the other factors are unit records. -/
def gaussianFractionPowerLoad (q exponent wire : ℕ) : AddressedGate :=
  let n := 3 * 2 ^ q
  let S := gaussianFractionSchedule q .mul
  let i := wire % S.width
  if i < n then
    if wire / S.width < exponent then .copy i else .constant (oneFractionBit q i)
  else if i < 2 * n then .constant (oneFractionBit q (i - n)) else .constant false

/-- Read one Gaussian fraction, then compute a power in a complete balanced bank. -/
abbrev gaussianFractionPowerSchedule (q rounds exponent : ℕ) : LayerSchedule :=
  (bitSource (3 * 2 ^ q)).routeInto
    (encodedProductBank (3 * 2 ^ q) rounds (gaussianFractionSchedule q .mul) rfl)
    (gaussianFractionPowerLoad q exponent)

private theorem gaussianFractionPowerLoad_correct {q t : ℕ} (x : GaussianFraction) (exponent : ℕ) :
    let S := gaussianFractionSchedule q .mul
    let n := 3 * 2 ^ q
    let values := fun k => if k < exponent then x else 1
    (fun i : Fin (2 ^ t * S.width) => (gaussianFractionPowerLoad q exponent i.val).eval
      ((bitSource n).contents (gaussianFractionRecordBits x) 0)) =
      encodedProductInputs S (gaussianFractionLiteralCount q .mul) gaussianFractionRecordBits
        values 1 := by
  intro S n values
  funext i
  obtain ⟨block, bit, he⟩ := exists_block_address i
  have hi : i = ⟨block.val * S.width + bit.val, block_address_lt block bit⟩ := Fin.ext he
  rw [hi]
  change (if (block.val * S.width + bit.val) % S.width < n then
    if (block.val * S.width + bit.val) / S.width < exponent
      then .copy ((block.val * S.width + bit.val) % S.width)
      else .constant (oneFractionBit q ((block.val * S.width + bit.val) % S.width))
    else if (block.val * S.width + bit.val) % S.width < 2 * n then
      .constant (oneFractionBit q ((block.val * S.width + bit.val) % S.width - n))
    else AddressedGate.constant false).eval _ = _
  simp only [encodedProductInputs, LayerSchedule.packBlocks, block_address_div block bit,
    block_address_mod block bit]
  have hL : S.literalCount = 2 * n := gaussianFractionLiteralCount q .mul
  by_cases h : bit.val < n
  · have hl : bit.val < S.literalCount := by rw [hL]; omega
    rw [ite_eq_left h, dite_eq_left hl]
    have h' : bit.val < 3 * 2 ^ q := h
    simp only [binaryBitInputs, carryInputs, Fin.val_cast, dite_eq_left h']
    by_cases hk : block.val < exponent
    · rw [ite_eq_left hk, AddressedGate.eval]
      change (bitSource n).contents (gaussianFractionRecordBits x) 0 bit.val =
        gaussianFractionRecordBits (if block.val < exponent then x else 1) ⟨bit.val, h⟩
      rw [ite_eq_left hk]
      exact bitSource_contents (gaussianFractionRecordBits (q := q) x) ⟨bit.val,h⟩
    · rw [ite_eq_right hk, AddressedGate.eval]
      change oneFractionBit q bit.val = gaussianFractionRecordBits (if block.val < exponent then x
        else 1) ⟨bit.val, h⟩
      rw [ite_eq_right hk]
      exact (gaussianFractionRecordBits_one ⟨bit.val, h⟩).symm
  · rw [ite_eq_right h]
    by_cases k : bit.val < 2 * n
    · have hk : bit.val < S.literalCount := hL.symm ▸ k
      rw [ite_eq_left k, dite_eq_left hk, AddressedGate.eval]
      have h' : ¬ bit.val < 3 * 2 ^ q := h
      simp only [binaryBitInputs, carryInputs, Fin.val_cast, dite_eq_right h']
      exact (gaussianFractionRecordBits_one (q := q) ⟨bit.val - n, by omega⟩).symm
    · have hk : ¬ bit.val < S.literalCount := hL.symm ▸ k
      rw [ite_eq_right k, dite_eq_right hk, AddressedGate.eval]

/-- The result records the exact integer numerator and denominator of the finite power. -/
theorem gaussianFractionPowerSchedule_eval {q t exponent : ℕ} (hq : 3 ≤ 2 ^ q) (h : exponent
    ≤ 2 ^ t)
    (x : GaussianFraction) (bit : Fin (3 * 2 ^ q)) :
    (gaussianFractionPowerSchedule q t exponent).circuit.eval (gaussianFractionRecordBits x) bit =
      gaussianFractionRecordBits (x.pow exponent) bit := by
  let S := gaussianFractionSchedule q .mul
  have hpos : 0 < 3 * 2 ^ q := Nat.mul_pos (by decide) (Nat.two_pow_pos q)
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents,
    gaussianFractionPowerLoad_correct,
    ← LayerSchedule.eval_eq_contents]
  rw [encodedProductBank_eval hpos S (gaussianFractionLiteralCount q .mul) rfl
    gaussianFractionRecordBits
    (fun k => if k < exponent then x else 1) 1 (fun x y i => gaussianFractionRecord_eval hq .mul x y
      (fun h => by cases h) i) bit,
    prod_range_copies, min_eq_right h, GaussianFraction.unreducedFractionMonoid_pow]

/-- The power directory needs only the block index and position of the two unit bits. -/
theorem gaussianFractionPowerDirectory {q t exponent : List Bool → ℕ}
    (hq : UnaryFn q) (ht : UnaryFn t) (he : DirectoryNat exponent) :
    LayerDirectory (fun x => gaussianFractionPowerSchedule (q x) (t x) (exponent x)) := by
  let c := DirectoryNat.constant
  let w := DirectoryNat.twoPow hq
  let n := (c 3).mul w
  let S := gaussianFractionDirectory hq .mul
  apply (LayerDirectory.source n).routeInto (S.encodedProductBank n ht (fun _ => rfl))
  intro shape layer wire hs _ hw
  let W := S.width.comp hs
  let N := n.comp hs
  let k := hw.mod W
  let one := fun {addr : List Bool → ℕ} (h : DirectoryNat addr) =>
    DirectoryGate.test ((h.eq (c 0)).or (h.eq ((c 2).mul (w.comp hs))))
  exact .branch (k.lt N) (.branch ((hw.div W).lt (he.comp hs)) (.copy k) (one k))
    (.branch (k.lt ((c 2).mul N)) (one (k.sub N)) (DirectoryGate.constant false))

end RelativizedClasses
