import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Poly.PrefixPacking

/-! # Parallel sums of bank products of dense polynomial prefixes -/

namespace RelativizedClasses

open Complexity
open scoped Polynomial BigOperators

/-- Run one full product bank per pair of output and summand indices. -/
abbrev polynomialProductsStage (source : LayerSchedule) (q : ℕ) (route : ℕ → AddressedGate) :=
  source.routeInto ((densePolynomialProductBank q q).replicate (2 ^ q * 2 ^ q)) route

/-- Present the low polynomial prefix in each product block to the corresponding sum block. -/
def polynomialProductSumRoute (q wire : ℕ) : AddressedGate :=
  let W := (densePolynomialSumBank q q).width
  let A := (densePolynomialLinearOp q false).width
  let out := wire / W
  let term := wire % W / A
  let bit := wire % W % A
  if bit < 2 ^ q * 2 ^ q then .copy ((out * 2 ^ q + term) * (densePolynomialProductBank q
    q).width + bit)
    else .constant false

/-- Each parallel sum adds all the products for one output polynomial. -/
abbrev polynomialProductSums (source : LayerSchedule) (q : ℕ) (route : ℕ → AddressedGate)
    : LayerSchedule :=
  (polynomialProductsStage source q route).routeInto ((densePolynomialSumBank q q).replicate
    (2 ^ q))
    (polynomialProductSumRoute q)

private theorem polynomialProductsStage_bit {source : LayerSchedule} {q : ℕ} {route : ℕ →
    AddressedGate}
    (input : Fin source.literalCount → Bool) (values : Fin (2 ^ q * 2 ^ q) → ℕ → (ZMod (2 ^
      (2 ^ q)))[X])
    (hinput : (fun w : Fin ((densePolynomialProductBank q q).replicate (2 ^ q * 2 ^
      q)).literalCount =>
      (route w.val).eval (source.contents input source.depth)) =
      (densePolynomialProductBank q q).packBlocks (fun i => densePolynomialProductBankInputs
        (values i)))
    (slot : Fin (2 ^ q * 2 ^ q)) (bit : Fin (2 ^ q * 2 ^ q)) :
    (polynomialProductsStage source q route).contents input (polynomialProductsStage source
      q route).depth
      (slot.val * (densePolynomialProductBank q q).width + bit.val) =
      polynomialPrefixBits (∏ x ∈ Finset.range (2 ^ q), values slot x) bit := by
  let P := densePolynomialProductBank q q
  let j : Fin P.width := bit.castLE P.resultCount_le
  rw [LayerSchedule.routeInto_contents, hinput]
  change (P.replicate _).contents _ P.depth (slot.val * P.width + j.val) = _
  rw [P.replicate_contents _ P.depth slot j]
  change P.contents _ P.depth bit.val = _
  rw [← P.eval_eq_contents _ bit, densePolynomialProductBank_eval]

private theorem polynomialProductSumRoute_eval {q : ℕ} {prior : ℕ → Bool}
    (values : Fin (2 ^ q * 2 ^ q) → ℕ → (ZMod (2 ^ (2 ^ q)))[X])
    (hval : ∀ (slot : Fin (2 ^ q * 2 ^ q)) (bit : Fin (2 ^ q * 2 ^ q)),
      prior (slot.val * (densePolynomialProductBank q q).width + bit.val) =
        polynomialPrefixBits (∏ x ∈ Finset.range (2 ^ q), values slot x) bit)
    (row term : Fin (2 ^ q)) (bit : Fin (densePolynomialLinearOp q false).width) :
    let j : Fin (densePolynomialSumBank q q).width := ⟨term.val * (densePolynomialLinearOp q
      false).width + bit.val,
      block_address_lt term bit⟩
    (polynomialProductSumRoute q (row.val * (densePolynomialSumBank q q).width + j.val)).eval
      prior =
      densePolynomialSumBankInputs (fun k => if h : k < 2 ^ q then
        ∏ x ∈ Finset.range (2 ^ q), values ⟨row.val * 2 ^ q + k, block_address_lt row ⟨k, h⟩⟩ x
        else 0) j := by
  intro j
  have hd : j.val / (densePolynomialLinearOp q false).width = term.val := block_address_div term bit
  have hm : j.val % (densePolynomialLinearOp q false).width = bit.val := block_address_mod term bit
  let summands := fun k => if h : k < 2 ^ q then
    ∏ x ∈ Finset.range (2 ^ q), values ⟨row.val * 2 ^ q + k, block_address_lt row ⟨k, h⟩⟩ x else 0
  change _ = densePolynomialSumBankInputs summands j
  have hsum := polynomialPrefixBlock_bit (densePolynomialLinearOp q false) rfl summands term bit
  change densePolynomialSumBankInputs summands j = _ at hsum
  rw [hsum]
  simp only [polynomialProductSumRoute, block_address_div row j, block_address_mod row j, hd, hm]
  dsimp only [summands]
  simp only [dite_eq_left term.isLt]
  by_cases hb : bit.val < 2 ^ q * 2 ^ q
  · rw [ite_eq_left hb, dite_eq_left hb, AddressedGate.eval]
    exact hval ⟨row.val * 2 ^ q + term.val, block_address_lt row term⟩ ⟨bit.val, hb⟩
  · rw [ite_eq_right hb, dite_eq_right hb, AddressedGate.eval]

private theorem polynomialProductSumRoute_pack {q : ℕ} {prior : ℕ → Bool}
    (values : Fin (2 ^ q * 2 ^ q) → ℕ → (ZMod (2 ^ (2 ^ q)))[X])
    (hval : ∀ (slot : Fin (2 ^ q * 2 ^ q)) (bit : Fin (2 ^ q * 2 ^ q)),
      prior (slot.val * (densePolynomialProductBank q q).width + bit.val) =
        polynomialPrefixBits (∏ x ∈ Finset.range (2 ^ q), values slot x) bit) :
    (fun w : Fin ((densePolynomialSumBank q q).replicate (2 ^ q)).literalCount =>
      (polynomialProductSumRoute q w.val).eval prior) =
      (densePolynomialSumBank q q).packBlocks (fun (row : Fin (2 ^ q)) =>
        densePolynomialSumBankInputs (fun k => if h : k < 2 ^ q then
          ∏ x ∈ Finset.range (2 ^ q), values ⟨row.val * 2 ^ q + k, block_address_lt row ⟨k, h⟩⟩ x
          else 0)) := by
  funext wire
  obtain ⟨row, j, h⟩ := exists_block_address wire
  obtain ⟨term, bit, he⟩ := exists_block_address (show Fin (2 ^ q * (densePolynomialLinearOp q
    false).width) from j)
  have eq : j = (⟨term.val * (densePolynomialLinearOp q false).width + bit.val,
    block_address_lt term bit⟩ :
      Fin (densePolynomialSumBank q q).width) := Fin.ext he
  simp only [LayerSchedule.packBlocks, h, block_address_div row j, block_address_mod row j,
    dite_eq_left j.isLt]
  change (polynomialProductSumRoute q (row.val * (densePolynomialSumBank q q).width +
    j.val)).eval prior =
    densePolynomialSumBankInputs (fun k => if h : k < 2 ^ q then
      ∏ x ∈ Finset.range (2 ^ q), values ⟨row.val * 2 ^ q + k, block_address_lt row ⟨k, h⟩⟩ x
        else 0) j
  rw [eq]
  exact polynomialProductSumRoute_eval values hval row term bit

/-- The child-bank routing specifies which factors contribute to each output polynomial. -/
theorem polynomialProductSums_contents {source : LayerSchedule} {q : ℕ} {route : ℕ → AddressedGate}
    (input : Fin source.literalCount → Bool) (values : Fin (2 ^ q * 2 ^ q) → ℕ → (ZMod (2 ^
      (2 ^ q)))[X])
    (hinput : (fun w : Fin ((densePolynomialProductBank q q).replicate (2 ^ q * 2 ^
      q)).literalCount =>
      (route w.val).eval (source.contents input source.depth)) =
      (densePolynomialProductBank q q).packBlocks (fun i => densePolynomialProductBankInputs
        (values i)))
    (row : Fin (2 ^ q)) (bit : Fin (2 ^ q * 2 ^ q)) :
    (polynomialProductSums source q route).contents input (polynomialProductSums source q
      route).depth
      (row.val * (densePolynomialSumBank q q).width + bit.val) =
      polynomialPrefixBits (∑ j : Fin (2 ^ q), ∏ x ∈ Finset.range (2 ^ q),
        values ⟨row.val * 2 ^ q + j.val, block_address_lt row j⟩ x) bit := by
  let S := densePolynomialSumBank q q
  let w : Fin S.width := bit.castLE S.resultCount_le
  rw [LayerSchedule.routeInto_contents,
    polynomialProductSumRoute_pack values (polynomialProductsStage_bit input values hinput)]
  change (S.replicate _).contents _ S.depth (row.val * S.width + w.val) = _
  rw [S.replicate_contents _ S.depth row w]
  change S.contents _ S.depth bit.val = _
  rw [← S.eval_eq_contents _ bit, densePolynomialSumBank_eval]
  rw [← Fin.sum_univ_eq_sum_range]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [dite_eq_left j.isLt]

/-- The intermediate sum-of-product addresses are arithmetic on the bank indices. -/
theorem polynomialProductSumsDirectory {source : List Bool → LayerSchedule} (hs : LayerDirectory
    source)
    {q : List Bool → ℕ} (hq : UnaryFn q) {route : List Bool → ℕ → AddressedGate}
    (hr : DirectoryRouter (fun shape _ wire => route shape wire)) :
    LayerDirectory (fun x => polynomialProductSums (source x) (q x) (route x)) := by
  let n := DirectoryNat.twoPow hq
  let P := densePolynomialProductBankDirectory hq hq
  let S := densePolynomialSumBankDirectory hq hq
  apply (hs.routeInto (P.replicate (n.mul n)) hr).routeInto (S.replicate n)
  intro shape layer wire hx _ hw
  let w := S.width.comp hx
  let a := (densePolynomialLinearOpDirectory hq false).width.comp hx
  let v := n.comp hx
  let o := hw.div w
  let j := (hw.mod w).div a
  let i := (hw.mod w).mod a
  exact .branch (i.lt (v.mul v)) (.copy ((((o.mul v).add j).mul (P.width.comp hx)).add i))
    (DirectoryGate.constant false)

end RelativizedClasses
