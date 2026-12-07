import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.SpecializedReadPrefixBank
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Readout.SpecializedReadDifference

/-! # The endpoint products feed both ordered variation banks -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- Read the presence plane and then the positivity plane of each endpoint. -/
def sturmProductVariationRoute (q wire : ℕ) : AddressedGate :=
  let V := signVariationSchedule q
  let N := 2 ^ q
  let bit := wire % V.width
  let row := bit % N
  let arm := wire / V.width * N + row
  if bit < 2 * N then
    .conj (arm * (sturmSignReduction (q + 1)).width + bit / N) ((sturmPrefixProducts q).width + row)
  else .constant false

/-- Route the endpoint products to the exact signed variation difference. -/
def sturmProductDifference (S : LayerSchedule) (q : ℕ) (E : SturmEndpointRegisters)
    : LayerSchedule :=
  (sturmPrefixFrame S q E).routeInto (sturmVariationDifference q) (sturmProductVariationRoute q)

private theorem sturmVariationIndex_read {S : LayerSchedule} {q : ℕ} (E : SturmEndpointRegisters)
    (input : Fin S.literalCount → Bool) (degrees : List ℕ) (left right : SignType)
    (factor : ℕ → SignType) (h : SturmEndpointRegisterReads (q := q) E (S.contents input S.depth)
      degrees left right factor) (side plane : Fin 2) (row : Fin (2 ^ q)) :
    let B := sturmPrefixFrame S q E
    let V := signVariationSchedule q
    let i : Fin V.width := ⟨plane.val * 2 ^ q + row.val,
      (block_address_lt plane row).trans_le V.literalCount_le⟩
    (sturmProductVariationRoute q (side.val * V.width + i.val)).eval (B.contents input B.depth) =
      if plane.val = 0 then (sturmEndpointFeed degrees left right factor (decide (side.val
        = 0)) row).isSome
      else (sturmEndpointFeed degrees left right factor (decide (side.val = 0)) row).getD
        false := by
  intro B V i
  let arm : Fin (2 * 2 ^ q) := ⟨side.val * 2 ^ q + row.val, block_address_lt side row⟩
  have hr : sturmProductRow arm = row := Fin.ext (block_address_mod side row)
  have hs : decide (arm.val < 2 ^ q) = decide (side.val = 0) := by
    by_cases h0 : side.val = 0
    · rw [decide_eq_true h0, decide_eq_true]
      simp only [arm, h0, Nat.zero_mul, Nat.zero_add]
      exact row.isLt
    · have h1 : side.val = 1 := by have := side.isLt; omega
      rw [decide_eq_false h0, decide_eq_false]
      simp only [arm, h1, Nat.one_mul]
      omega
  have hDiv : (side.val * V.width + i.val) / (signVariationSchedule q).width = side.val :=
    block_address_div side i
  have hMod : (side.val * V.width + i.val) % (signVariationSchedule q).width = i.val :=
    block_address_mod side i
  unfold sturmProductVariationRoute
  dsimp only
  rw [hDiv, hMod]
  change (if plane.val * 2 ^ q + row.val < 2 * 2 ^ q then
    AddressedGate.conj ((side.val * 2 ^ q + (plane.val * 2 ^ q + row.val) % 2 ^ q) *
      (sturmSignReduction (q + 1)).width + (plane.val * 2 ^ q + row.val) / 2 ^ q)
      ((sturmPrefixProducts q).width + (plane.val * 2 ^ q + row.val) % 2 ^ q)
    else .constant false).eval (B.contents input B.depth) = _
  rw [ite_eq_left (block_address_lt plane row), block_address_div plane row, block_address_mod
    plane row,
    AddressedGate.eval, sturmPrefixFrame_sign E input degrees left right factor h arm plane,
    sturmPrefixFrame_active E input degrees left right factor h row, hr, hs]
  by_cases active : row.val < degrees.length
  · rw [decide_eq_true active, Bool.and_true, sturmEndpointFeed, ite_eq_left active, sturmSignBit]
  · rw [decide_eq_false active, Bool.and_false, sturmEndpointFeed, ite_eq_right active]
    split <;> rfl

private theorem sturmVariationPack_at (V : LayerSchedule) {blocks : ℕ}
    (args : Fin blocks → Fin V.literalCount → Bool) (side : Fin blocks) (i : Fin V.width) :
    V.packBlocks args ⟨side.val * V.width + i.val, block_address_lt side i⟩ =
      if hi : i.val < V.literalCount then args side ⟨i.val, hi⟩ else false := by
  simp only [LayerSchedule.packBlocks, block_address_div side i, block_address_mod side i]

private theorem sturmProductDifference_arguments {S : LayerSchedule} {q : ℕ}
    (E : SturmEndpointRegisters)
    (input : Fin S.literalCount → Bool) (degrees : List ℕ) (left right : SignType)
    (factor : ℕ → SignType) (h : SturmEndpointRegisterReads (q := q) E (S.contents input S.depth)
      degrees left right factor) :
    let B := sturmPrefixFrame S q E
    (fun k : Fin (sturmVariationDifference q).literalCount =>
      (sturmProductVariationRoute q k.val).eval (B.contents input B.depth)) =
    sturmVariationArguments (sturmEndpointFeed degrees left right factor true)
      (sturmEndpointFeed degrees left right factor false) := by
  intro B
  funext k
  let V := signVariationSchedule q
  obtain ⟨side, i, hk⟩ := exists_block_address (show Fin (2 * V.width) from k)
  have hAddr : k = (⟨side.val * V.width + i.val, block_address_lt side i⟩ : Fin (2 * V.width))
    := Fin.ext hk
  rw [hAddr]
  unfold sturmVariationArguments
  rw [sturmVariationPack_at V _ side i]
  by_cases hi : i.val < 2 * 2 ^ q
  · rw [dite_eq_left (show i.val < V.literalCount from hi)]
    let ix : Fin (2 * 2 ^ q) := ⟨i.val, hi⟩
    obtain ⟨plane, row, he⟩ := exists_block_address ix
    have hIx : i = ⟨plane.val * 2 ^ q + row.val,
      (block_address_lt plane row).trans_le V.literalCount_le⟩ := Fin.ext he
    subst i
    refine (sturmVariationIndex_read E input degrees left right factor h side plane row).trans ?_
    have hb : (if side.val = 0 then sturmEndpointFeed (N := 2 ^ q) degrees left right factor true
        else sturmEndpointFeed degrees left right factor false) =
        sturmEndpointFeed degrees left right factor (decide (side.val = 0)) := by
      by_cases hSide : side.val = 0
      · rw [ite_eq_left hSide, decide_eq_true hSide]
      · rw [ite_eq_right hSide, decide_eq_false hSide]
    rw [hb, signVariationInputs]
    by_cases h0 : plane.val = 0
    · have hInside : plane.val * 2 ^ q + row.val < 2 ^ q := by
        rw [h0, Nat.zero_mul, Nat.zero_add]
        exact row.isLt
      rw [ite_eq_left h0, carryInputs, dite_eq_left hInside]
      congr 2
      exact Fin.ext (by simp only [h0, Nat.zero_mul, Nat.zero_add])
    · have h1 : plane.val = 1 := by have := plane.isLt; omega
      have hInside : ¬ plane.val * 2 ^ q + row.val < 2 ^ q := by rw [h1, Nat.one_mul]; omega
      rw [ite_eq_right h0, carryInputs, dite_eq_right hInside]
      congr 2
      exact Fin.ext (by
        change row.val = plane.val * 2 ^ q + row.val - 2 ^ q; rw [h1, Nat.one_mul]; omega)
  · rw [dite_eq_right (show ¬ i.val < V.literalCount from hi)]
    have hMod : (side.val * V.width + i.val) % (signVariationSchedule q).width = i.val :=
      block_address_mod side i
    unfold sturmProductVariationRoute
    dsimp only
    rw [hMod, ite_eq_right hi, AddressedGate.eval]

/-- The two factored endpoint lists give exactly the integer difference in the output word. -/
theorem sturmProductDifference_eval {S : LayerSchedule} {q : ℕ} (E : SturmEndpointRegisters)
    (input : Fin S.literalCount → Bool) (degrees : List ℕ) (left right : SignType)
    (factor : ℕ → SignType) (h : SturmEndpointRegisterReads (q := q) E (S.contents input S.depth)
      degrees left right factor) (bit : Fin (2 ^ q)) :
    (sturmProductDifference S q E).circuit.eval input bit =
      modularBit ((↑(signVariation (List.ofFn (sturmEndpointFeed (N := 2 ^ q) degrees left right
        factor true))) -
        ↑(signVariation (List.ofFn (sturmEndpointFeed (N := 2 ^ q) degrees left right factor
          false))) : ℤ) :
        ZMod (2 ^ (2 ^ q))) bit := by
  refine ((sturmProductDifference S q E).eval_eq_contents input bit).trans ?_
  have hComp := LayerSchedule.routeInto_contents (sturmPrefixFrame S q E)
    (sturmVariationDifference q) (sturmProductVariationRoute q) input
  refine (congrFun hComp bit.val).trans ?_
  rw [sturmProductDifference_arguments E input degrees left right factor h]
  exact ((sturmVariationDifference q).eval_eq_contents _ bit).symm.trans
    (sturmVariationDifference_eval _ _ bit)

/-- The schedule that forms endpoint sign products and subtracts their variation counts has a
polynomial-time directory. -/
theorem sturmProductDifferenceDirectory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {q : List Bool → ℕ} (hq : UnaryFn q) {E : List Bool → SturmEndpointRegisters}
    (hi : SturmBitAddress (fun x => (E x).initial)) (hp : SturmBitAddress (fun x => (E x).parity))
    (hf : SturmBitAddress (fun x => (E x).factors)) (ha : SturmBitAddress (fun x => (E x).active)) :
    LayerDirectory (fun x => sturmProductDifference (S x) (q x) (E x)) := by
  let c := DirectoryNat.constant
  let V := signVariationDirectory hq
  let N := DirectoryNat.twoPow hq
  let R := sturmSignReductionDirectory (hq.add (UnaryFn.const 1))
  let P := R.replicate ((c 2).mul N)
  unfold sturmProductDifference
  apply (sturmPrefixFrameDirectory hS hq hi hp hf ha).routeInto (sturmVariationDifferenceDirectory
    hq)
  intro shape layer wire hx _ hw
  let v := V.width.comp hx
  let n := N.comp hx
  let bit := hw.mod v
  let row := bit.mod n
  let arm := ((hw.div v).mul n).add row
  exact .branch (bit.lt ((c 2).mul n))
    (.conj ((arm.mul (R.width.comp hx)).add (bit.div n)) ((P.width.comp hx).add row))
    (DirectoryGate.constant false)

end RelativizedClasses
