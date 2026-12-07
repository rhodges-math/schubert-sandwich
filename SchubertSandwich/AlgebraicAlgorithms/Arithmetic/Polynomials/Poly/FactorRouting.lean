import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Poly.ProductSums

/-! # Address the polynomial factors of each output coefficient bank -/

namespace RelativizedClasses

open Complexity
open scoped Polynomial BigOperators

private theorem densePolynomialProductBankInputs_bit {q t : ℕ}
    (values : ℕ → (ZMod (2 ^ (2 ^ q)))[X])
    (j : Fin (2 ^ t)) (bit : Fin (convolutionSeparated q).width) :
    densePolynomialProductBankInputs values
        ⟨j.val * (convolutionSeparated q).width + bit.val, block_address_lt j bit⟩ =
      if h : bit.val < 2 ^ q * 2 ^ q then polynomialPrefixBits (values j.val) ⟨bit.val, h⟩
      else false :=
  polynomialPrefixBlock_bit (convolutionSeparated q) rfl values j bit

/-- Decode the output, summand, factor and bit of one packed operand route. -/
def polynomialProductFactorRoute (q : ℕ) (factor : ℕ → ℕ → ℕ → ℕ → AddressedGate)
    (wire : ℕ) : AddressedGate :=
  let bank := (densePolynomialProductBank q q).width
  let width := (convolutionSeparated q).width
  let slot := wire / bank
  let inside := wire % bank
  let bit := inside % width
  if bit < 2 ^ q * 2 ^ q then factor (slot / (2 ^ q)) (slot % (2 ^ q)) (inside / width) bit
  else .constant false

private theorem polynomialProductFactorRoute_pack {source : LayerSchedule} {q : ℕ}
    {factor : ℕ → ℕ → ℕ → ℕ → AddressedGate} (input : Fin source.literalCount → Bool)
    (values : ℕ → ℕ → ℕ → (ZMod (2 ^ (2 ^ q)))[X])
    (hfactor : ∀ (o term j : Fin (2 ^ q)) (bit : Fin (2 ^ q * 2 ^ q)), (factor o.val term.val
      j.val bit.val).eval
      (source.contents input source.depth) = polynomialPrefixBits (values o.val term.val
        j.val) bit) :
    (fun w : Fin ((densePolynomialProductBank q q).replicate (2 ^ q * 2 ^ q)).literalCount =>
      (polynomialProductFactorRoute q factor w.val).eval (source.contents input source.depth)) =
      (densePolynomialProductBank q q).packBlocks (fun i =>
        densePolynomialProductBankInputs (values (i.val / (2 ^ q)) (i.val % (2 ^ q)))) := by
  funext wire
  obtain ⟨slot, inside, h⟩ := exists_block_address wire
  obtain ⟨o, term, hs⟩ := exists_block_address (show Fin (2 ^ q * 2 ^ q) from slot)
  obtain ⟨j, k, hi⟩ := exists_block_address (show Fin (2 ^ q * (convolutionSeparated q).width)
    from inside)
  let localWire : Fin (densePolynomialProductBank q q).width :=
    ⟨j.val * (convolutionSeparated q).width + k.val, block_address_lt j k⟩
  have he : inside = localWire := Fin.ext hi
  have hs₀ : slot.val / (2 ^ q) = o.val := by rw [hs]; exact block_address_div o term
  have hs₁ : slot.val % (2 ^ q) = term.val := by rw [hs]; exact block_address_mod o term
  simp only [polynomialProductFactorRoute, LayerSchedule.packBlocks, h, block_address_div
    slot inside,
    block_address_mod slot inside, dite_eq_left inside.isLt, hs₀, hs₁]
  change (if inside.val % (convolutionSeparated q).width < 2 ^ q * 2 ^ q then
    factor o.val term.val (inside.val / (convolutionSeparated q).width)
      (inside.val % (convolutionSeparated q).width) else AddressedGate.constant false).eval
        (source.contents input source.depth) = densePolynomialProductBankInputs (values o.val
          term.val) inside
  rw [he]
  have hd : localWire.val / (convolutionSeparated q).width = j.val := block_address_div j k
  have hm : localWire.val % (convolutionSeparated q).width = k.val := block_address_mod j k
  rw [hd, hm]
  change _ = densePolynomialProductBankInputs (values o.val term.val) ⟨_, block_address_lt j k⟩
  rw [densePolynomialProductBankInputs_bit]
  by_cases hk : k.val < 2 ^ q * 2 ^ q
  · rw [ite_eq_left hk, dite_eq_left hk]
    exact hfactor o term j ⟨k.val, hk⟩
  · rw [ite_eq_right hk, dite_eq_right hk, AddressedGate.eval]

/-- The output polynomials are the sums of the products of the designated factors. -/
theorem polynomialProductSums_routedContents {source : LayerSchedule} {q : ℕ}
    {factor : ℕ → ℕ → ℕ → ℕ → AddressedGate} (input : Fin source.literalCount → Bool)
    (values : ℕ → ℕ → ℕ → (ZMod (2 ^ (2 ^ q)))[X])
    (hfactor : ∀ (o term j : Fin (2 ^ q)) (bit : Fin (2 ^ q * 2 ^ q)), (factor o.val term.val
      j.val bit.val).eval
      (source.contents input source.depth) = polynomialPrefixBits (values o.val term.val j.val) bit)
    (o : Fin (2 ^ q)) (bit : Fin (2 ^ q * 2 ^ q)) :
    let S := polynomialProductSums source q (polynomialProductFactorRoute q factor)
    S.contents input S.depth (o.val * (densePolynomialSumBank q q).width + bit.val) =
      polynomialPrefixBits (∑ term : Fin (2 ^ q), ∏ j ∈ Finset.range (2 ^ q), values o.val
        term.val j) bit := by
  intro S
  refine (polynomialProductSums_contents input _
    (polynomialProductFactorRoute_pack input values hfactor) o bit).trans ?_
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  change (∏ k ∈ Finset.range (2 ^ q), values ((o.val * 2 ^ q + j.val) / (2 ^ q))
    ((o.val * 2 ^ q + j.val) % (2 ^ q)) k) = _
  rw [block_address_div o j, block_address_mod o j]

/-- All four factor indices are obtained by compact address arithmetic. -/
theorem polynomialProductFactorDirectory {q : List Bool → ℕ} (hq : UnaryFn q)
    {factor : List Bool → ℕ → ℕ → ℕ → ℕ → AddressedGate}
    (hf : ∀ {shape : List Bool → List Bool} {o term j bit : List Bool → ℕ},
      shape ∈ FP → DirectoryNat o → DirectoryNat term → DirectoryNat j → DirectoryNat bit →
      DirectoryGate (fun x => factor (shape x) (o x) (term x) (j x) (bit x))) :
    DirectoryRouter (fun shape _ wire => polynomialProductFactorRoute (q shape) (factor
      shape) wire) := by
  intro shape layer wire hs _ hw
  let n := (DirectoryNat.twoPow hq).comp hs
  let W := (densePolynomialProductBankDirectory hq hq).width.comp hs
  let P := (convolutionSeparatedDirectory hq).width.comp hs
  let slot := hw.div W
  let inside := hw.mod W
  let bit := inside.mod P
  exact .branch (bit.lt (n.mul n)) (hf hs (slot.div n) (slot.mod n) (inside.div P) bit)
    (DirectoryGate.constant false)

end RelativizedClasses
