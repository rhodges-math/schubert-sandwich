import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.SparseProducts.Layout
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Poly.PrefixPacking

/-! # Exact packed products and retained input bits -/

namespace RelativizedClasses

open scoped Polynomial BigOperators

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

private theorem samplingSparseProductLoad_pack {q t queries : ℕ}
    (factor : ℕ → ℕ → ℕ → AddressedGate) (read : ℕ → Bool)
    (values : ℕ → ℕ → (Word q)[X])
    (hFactor : ∀ (query : Fin queries) (slot : Fin (2 ^ t)) (bit : Fin (2 ^ q * 2 ^ q)),
      (factor query.val slot.val bit.val).eval read = polynomialPrefixBits (values query.val
        slot.val) bit) :
    (fun w : Fin (samplingSparseProductFamily q t queries).literalCount =>
      (samplingSparseProductLoad q t factor w.val).eval read) =
      (densePolynomialProductBank q t).packBlocks
        (fun j : Fin queries => densePolynomialProductBankInputs (values j.val)) := by
  funext wire
  let P := densePolynomialProductBank q t
  let C := convolutionSeparated q
  obtain ⟨row, inside, hw⟩ := exists_block_address wire
  obtain ⟨slot, bit, hi⟩ := exists_block_address (show Fin (2 ^ t * C.width) from inside)
  let localWire : Fin P.width := ⟨slot.val * C.width + bit.val, block_address_lt slot bit⟩
  have hLiteral : inside.val < (densePolynomialProductBank q t).literalCount := inside.isLt
  have hWire : wire = ⟨row.val * (densePolynomialProductBank q t).width + inside.val,
      block_address_lt row inside⟩ := Fin.ext hw
  rw [hWire]
  simp only [samplingSparseProductLoad, LayerSchedule.packBlocks, block_address_div row inside,
    block_address_mod row inside, dite_eq_left hLiteral]
  change (if inside.val % C.width < 2 ^ q * 2 ^ q then
      factor row.val (inside.val / C.width) (inside.val % C.width) else AddressedGate.constant
        false).eval
    read = densePolynomialProductBankInputs (values row.val) inside
  rw [show inside = localWire from Fin.ext hi]
  rw [show localWire.val / C.width = slot.val from block_address_div slot bit,
    show localWire.val % C.width = bit.val from block_address_mod slot bit]
  have hBit := polynomialPrefixBlock_bit C rfl (values row.val) slot bit
  change densePolynomialProductBankInputs (values row.val) localWire = _ at hBit
  rw [hBit]
  by_cases h : bit.val < 2 ^ q * 2 ^ q
  · rw [ite_eq_left h, dite_eq_left h]
    exact hFactor row slot ⟨bit.val, h⟩
  · rw [ite_eq_right h, dite_eq_right h, AddressedGate.eval]

/-- Each output contains the product of its addressed factors and preserves the original prefix. -/
theorem samplingSparseProducts_contents {source : LayerSchedule} {q t queries retained : ℕ}
    {factor : ℕ → ℕ → ℕ → AddressedGate} (input : Fin source.literalCount → Bool)
    (values : ℕ → ℕ → (Word q)[X])
    (hFactor : ∀ (query : Fin queries) (slot : Fin (2 ^ t)) (bit : Fin (2 ^ q * 2 ^ q)),
      (factor query.val slot.val bit.val).eval (source.contents input source.depth) =
        polynomialPrefixBits (values query.val slot.val) bit) :
    let W := 2 ^ q * 2 ^ q
    let S := samplingSparseProducts source q t queries retained factor
    (∀ i : Fin retained, S.contents input S.depth i.val = source.contents input source.depth
      i.val) ∧
    (∀ (query : Fin queries) (bit : Fin W), S.contents input S.depth (retained + (query.val
      * W + bit.val)) =
      polynomialPrefixBits (∏ j ∈ Finset.range (2 ^ t), values query.val j) bit) := by
  intro W S
  let P := densePolynomialProductBank q t
  let F := samplingSparseProductFamily q t queries
  let load := samplingSparseProductLoad q t factor
  let gather := samplingSparseProductGather q t queries retained
  let frame := source.routeInto (F.carryAlong retained) (F.carryRoute load AddressedGate.copy)
  let out := bitSource (retained + queries * W)
  let args (j : Fin queries) : Fin P.literalCount → Bool := densePolynomialProductBankInputs
    (values j.val)
  let inputs := P.packBlocks args
  let hold (i : Fin retained) := source.contents input source.depth i.val
  have hFrame : frame.contents input frame.depth =
      (F.carryAlong retained).contents (F.carryInputs inputs hold) F.depth := by
    change (source.routeInto (F.carryAlong retained) (F.carryRoute load
      AddressedGate.copy)).contents
      input frame.depth = _
    rw [LayerSchedule.routeCarryAlong_contents, samplingSparseProductLoad_pack factor _
      values hFactor]
    simp only [AddressedGate.eval, inputs, args, hold]
    rfl
  constructor
  · intro i
    let pos : Fin (retained + queries * W) := i.castLE (Nat.le_add_right _ _)
    change (frame.routeInto out gather).contents input S.depth pos.val = _
    rw [LayerSchedule.routeInto_contents, bitSource_contents _ pos]
    change (samplingSparseProductGather q t queries retained i.val).eval (frame.contents input
      frame.depth) = _
    rw [samplingSparseProductGather, ite_eq_left i.isLt, AddressedGate.eval, hFrame,
      F.carryAlong_retained inputs hold le_rfl i]
  · intro query bit
    let pos : Fin (retained + queries * W) :=
      ⟨retained + (query.val * W + bit.val), Nat.add_lt_add_left (block_address_lt query bit) _⟩
    change (frame.routeInto out gather).contents input S.depth pos.val = _
    rw [LayerSchedule.routeInto_contents, bitSource_contents _ pos]
    change (samplingSparseProductGather q t queries retained (retained + (query.val * W +
      bit.val))).eval
      (frame.contents input frame.depth) = _
    have hLater : ¬ retained + (query.val * W + bit.val) < retained := by omega
    rw [samplingSparseProductGather, ite_eq_right hLater, Nat.add_sub_cancel_left,
      AddressedGate.eval, hFrame]
    rw [show (query.val * W + bit.val) / (2 ^ q * 2 ^ q) = query.val from block_address_div
      query bit,
      show (query.val * W + bit.val) % (2 ^ q * 2 ^ q) = bit.val from block_address_mod query bit]
    let j := bit.castLE P.resultCount_le
    change (F.carryAlong retained).contents (F.carryInputs inputs hold) F.depth (query.val *
      P.width + j.val) = _
    rw [F.carryAlong_core inputs hold (block_address_lt query j)]
    refine (P.replicate_contents args P.depth query j).trans ?_
    change P.contents (args query) P.depth bit.val = _
    rw [← P.eval_eq_contents (args query) bit]
    exact densePolynomialProductBank_eval (values query.val) bit

end RelativizedClasses
