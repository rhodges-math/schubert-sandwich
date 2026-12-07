import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Fraction.SumSchedule
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.ProductDirectory

/-! # Parallel sums of bank products of modular words -/

namespace RelativizedClasses

open Complexity
open scoped BigOperators

/-- Run one full product bank per pair of output and summand indices. -/
abbrev wordProductsStage (source : LayerSchedule) (q : ℕ) (route : ℕ → AddressedGate) :=
  source.routeInto ((wordProductBank q q).replicate (2 ^ q * 2 ^ q)) route

/-- Present the low word in each product block to the corresponding sum block. -/
def wordProductSumRoute (q wire : ℕ) : AddressedGate :=
  let W := (wordSumSchedule q).width
  let A := (carryAdderSchedule q).width
  let out := wire / W
  let term := wire % W / A
  let bit := wire % W % A
  if bit < 2 ^ q then .copy ((out * 2 ^ q + term) * (wordProductBank q q).width + bit)
    else .constant false

/-- Each parallel sum adds all the products for one output word. -/
abbrev wordProductSums (source : LayerSchedule) (q : ℕ) (route : ℕ → AddressedGate)
    : LayerSchedule :=
  (wordProductsStage source q route).routeInto ((wordSumSchedule q).replicate (2 ^ q))
    (wordProductSumRoute q)

private theorem wordProductsStage_bit {source : LayerSchedule} {q : ℕ} {route : ℕ → AddressedGate}
    (input : Fin source.literalCount → Bool) (values : Fin (2 ^ q * 2 ^ q) → ℕ → ZMod (2 ^ (2 ^ q)))
    (hinput : (fun w : Fin ((wordProductBank q q).replicate (2 ^ q * 2 ^ q)).literalCount =>
      (route w.val).eval (source.contents input source.depth)) =
      (wordProductBank q q).packBlocks (fun i => wordProductBankInputs (values i)))
    (slot : Fin (2 ^ q * 2 ^ q)) (bit : Fin (2 ^ q)) :
    (wordProductsStage source q route).contents input (wordProductsStage source q route).depth
      (slot.val * (wordProductBank q q).width + bit.val) =
      modularBit (∏ x ∈ Finset.range (2 ^ q), values slot x) bit := by
  let P := wordProductBank q q
  let j : Fin P.width := bit.castLE P.resultCount_le
  rw [LayerSchedule.routeInto_contents, hinput]
  change (P.replicate _).contents _ P.depth (slot.val * P.width + j.val) = _
  rw [P.replicate_contents _ P.depth slot j]
  change P.contents _ P.depth bit.val = _
  rw [← P.eval_eq_contents _ bit, wordProductBank_eval]

private theorem wordProductSumRoute_eval {q : ℕ} {prior : ℕ → Bool}
    (values : Fin (2 ^ q * 2 ^ q) → ℕ → ZMod (2 ^ (2 ^ q)))
    (hval : ∀ (slot : Fin (2 ^ q * 2 ^ q)) (bit : Fin (2 ^ q)),
      prior (slot.val * (wordProductBank q q).width + bit.val) =
        modularBit (∏ x ∈ Finset.range (2 ^ q), values slot x) bit)
    (row term : Fin (2 ^ q)) (bit : Fin (carryAdderSchedule q).width) :
    let j : Fin (wordSumSchedule q).width := ⟨term.val * (carryAdderSchedule q).width + bit.val,
      block_address_lt term bit⟩
    (wordProductSumRoute q (row.val * (wordSumSchedule q).width + j.val)).eval prior =
      wordSumInputs (fun k => if h : k < 2 ^ q then
        ∏ x ∈ Finset.range (2 ^ q), values ⟨row.val * 2 ^ q + k, block_address_lt row ⟨k, h⟩⟩ x
        else 0) j := by
  intro j
  have hd : j.val / (carryAdderSchedule q).width = term.val := block_address_div term bit
  have hm : j.val % (carryAdderSchedule q).width = bit.val := block_address_mod term bit
  let summands := fun k => if h : k < 2 ^ q then
    ∏ x ∈ Finset.range (2 ^ q), values ⟨row.val * 2 ^ q + k, block_address_lt row ⟨k, h⟩⟩ x else 0
  change _ = wordSumInputs summands j
  have hsum := wordSumInputs_bit summands term bit
  change wordSumInputs summands j = _ at hsum
  rw [hsum]
  simp only [wordProductSumRoute, block_address_div row j, block_address_mod row j, hd, hm]
  dsimp only [summands]
  simp only [dite_eq_left term.isLt]
  by_cases hb : bit.val < 2 ^ q
  · rw [ite_eq_left hb, dite_eq_left hb, AddressedGate.eval]
    exact hval ⟨row.val * 2 ^ q + term.val, block_address_lt row term⟩ ⟨bit.val, hb⟩
  · rw [ite_eq_right hb, dite_eq_right hb, AddressedGate.eval]

private theorem wordProductSumRoute_pack {q : ℕ} {prior : ℕ → Bool}
    (values : Fin (2 ^ q * 2 ^ q) → ℕ → ZMod (2 ^ (2 ^ q)))
    (hval : ∀ (slot : Fin (2 ^ q * 2 ^ q)) (bit : Fin (2 ^ q)),
      prior (slot.val * (wordProductBank q q).width + bit.val) =
        modularBit (∏ x ∈ Finset.range (2 ^ q), values slot x) bit) :
    (fun w : Fin ((wordSumSchedule q).replicate (2 ^ q)).literalCount =>
      (wordProductSumRoute q w.val).eval prior) =
      (wordSumSchedule q).packBlocks (fun (row : Fin (2 ^ q)) =>
        wordSumInputs (fun k => if h : k < 2 ^ q then
          ∏ x ∈ Finset.range (2 ^ q), values ⟨row.val * 2 ^ q + k, block_address_lt row ⟨k, h⟩⟩ x
          else 0)) := by
  funext wire
  obtain ⟨row, j, h⟩ := exists_block_address wire
  obtain ⟨term, bit, he⟩ := exists_block_address (show Fin (2 ^ q * (carryAdderSchedule
    q).width) from j)
  have eq : j = (⟨term.val * (carryAdderSchedule q).width + bit.val, block_address_lt term bit⟩ :
      Fin (wordSumSchedule q).width) := Fin.ext he
  simp only [LayerSchedule.packBlocks, h, block_address_div row j, block_address_mod row j,
    dite_eq_left j.isLt]
  change (wordProductSumRoute q (row.val * (wordSumSchedule q).width + j.val)).eval prior =
    wordSumInputs (fun k => if h : k < 2 ^ q then
      ∏ x ∈ Finset.range (2 ^ q), values ⟨row.val * 2 ^ q + k, block_address_lt row ⟨k, h⟩⟩ x
        else 0) j
  rw [eq]
  exact wordProductSumRoute_eval values hval row term bit

/-- The child-bank routing specifies which factors contribute to each output word. -/
theorem wordProductSums_contents {source : LayerSchedule} {q : ℕ} {route : ℕ → AddressedGate}
    (input : Fin source.literalCount → Bool) (values : Fin (2 ^ q * 2 ^ q) → ℕ → ZMod (2 ^ (2 ^ q)))
    (hinput : (fun w : Fin ((wordProductBank q q).replicate (2 ^ q * 2 ^ q)).literalCount =>
      (route w.val).eval (source.contents input source.depth)) =
      (wordProductBank q q).packBlocks (fun i => wordProductBankInputs (values i)))
    (row bit : Fin (2 ^ q)) :
    (wordProductSums source q route).contents input (wordProductSums source q route).depth
      (row.val * (wordSumSchedule q).width + bit.val) =
      modularBit (∑ j : Fin (2 ^ q), ∏ x ∈ Finset.range (2 ^ q),
        values ⟨row.val * 2 ^ q + j.val, block_address_lt row j⟩ x) bit := by
  let S := wordSumSchedule q
  let w : Fin S.width := bit.castLE S.resultCount_le
  rw [LayerSchedule.routeInto_contents,
    wordProductSumRoute_pack values (wordProductsStage_bit input values hinput)]
  change (S.replicate _).contents _ S.depth (row.val * S.width + w.val) = _
  rw [S.replicate_contents _ S.depth row w]
  change S.contents _ S.depth bit.val = _
  rw [← S.eval_eq_contents _ bit, wordSumSchedule_eval, ← Fin.sum_univ_eq_sum_range]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [dite_eq_left j.isLt]

/-- The intermediate sum-of-product addresses are arithmetic on the bank indices. -/
theorem wordProductSumsDirectory {source : List Bool → LayerSchedule} (hs : LayerDirectory source)
    {q : List Bool → ℕ} (hq : UnaryFn q) {route : List Bool → ℕ → AddressedGate}
    (hr : DirectoryRouter (fun shape _ wire => route shape wire)) :
    LayerDirectory (fun x => wordProductSums (source x) (q x) (route x)) := by
  let n := DirectoryNat.twoPow hq
  let P := wordProductBankDirectory hq hq
  let S := wordSumDirectory hq
  apply (hs.routeInto (P.replicate (n.mul n)) hr).routeInto (S.replicate n)
  intro shape layer wire hx _ hw
  let w := S.width.comp hx
  let a := (carryAdderDirectory hq).width.comp hx
  let v := n.comp hx
  let o := hw.div w
  let j := (hw.mod w).div a
  let i := (hw.mod w).mod a
  exact .branch (i.lt v) (.copy ((((o.mul v).add j).mul (P.width.comp hx)).add i))
    (DirectoryGate.constant false)

end RelativizedClasses
