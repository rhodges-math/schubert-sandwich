import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.ProjectedChart.PortHasse

/-! # Scale the chart denominator and compact the coordinate prefixes -/

namespace RelativizedClasses

open Complexity

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Only chart slot zero has a factor outside its Hasse derivative. -/
def projectedChartScale (m slot : ℕ) : ℕ := if slot = 0 then m + 1 else 1

/-- The contiguous layout puts the coordinate first, then exponent and bit. -/
def projectedChartPortAddress {q coords : ℕ} (slot : Fin coords) (d b : Fin (2 ^ q)) :
    Fin (coords * projectedChartPrefix q) :=
  ⟨slot.val * projectedChartPrefix q + (polynomialPrefixAddress d b).val,
    block_address_lt slot (polynomialPrefixAddress d b)⟩

/-- Load a coefficient word and the scale named by its coordinate slot. -/
def projectedChartScaleRoute (q m wire : ℕ) : AddressedGate :=
  let N := 2 ^ q
  let W := (productSchedule q).width
  let coefficient := wire / W
  let slot := coefficient / N
  let degree := coefficient % N
  let bit := wire % W
  if bit < N then .copy (slot * projectedChartWorkerWidth q + (degree * N + bit))
  else if bit < 2 * N then .constant ((projectedChartScale m slot).testBit (bit - N))
  else .constant false

/-- One multiplier per output coefficient, with all constant scales loaded in the routing layer. -/
abbrev projectedChartScaleBank (source : LayerSchedule) (q coords m : ℕ) : LayerSchedule :=
  source.routeInto ((productSchedule q).replicate (coords * 2 ^ q)) (projectedChartScaleRoute q m)

/-- Pack the low result words in the same coordinate and degree order as the input. -/
def projectedChartScaleGather (q wire : ℕ) : AddressedGate :=
  .copy (wire / 2 ^ q * (productSchedule q).width + wire % 2 ^ q)

/-- Return contiguous scaled chart coordinate prefixes. -/
abbrev projectedChartScaleSchedule (source : LayerSchedule) (q coords m : ℕ) : LayerSchedule :=
  (projectedChartScaleBank source q coords m).routeInto (bitSource (coords * projectedChartPrefix
    q))
    (projectedChartScaleGather q)

private def coefficientSlot {q coords : ℕ} (word : Fin (coords * 2 ^ q)) : Fin coords :=
  ⟨word.val / 2 ^ q, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos q)).mpr word.isLt⟩

private def scaleInputs {q coords : ℕ} (m : ℕ) (p : Fin coords → Polynomial (Word q))
    (word : Fin (coords * 2 ^ q)) : Fin (productSchedule q).literalCount → Bool :=
  let slot := coefficientSlot word
  carryInputs (modularBit ((p slot).coeff (word.val % 2 ^ q)))
    (modularBit ((projectedChartScale m slot.val : ℕ) : Word q))

private theorem projectedChartScaleRoute_pack {source : LayerSchedule} {q coords m : ℕ}
    (input : Fin source.literalCount → Bool) (p : Fin coords → Polynomial (Word q))
    (hCoeff : ∀ (slot : Fin coords) (d b : Fin (2 ^ q)),
      source.contents input source.depth
        (slot.val * projectedChartWorkerWidth q + (polynomialPrefixAddress d b).val) =
      modularBit ((p slot).coeff d.val) b) :
    (fun i : Fin ((productSchedule q).replicate (coords * 2 ^ q)).literalCount =>
      (projectedChartScaleRoute q m i.val).eval (source.contents input source.depth)) =
      (productSchedule q).packBlocks (scaleInputs m p) := by
  let P := productSchedule q
  funext i
  obtain ⟨word, bit, h⟩ := exists_block_address i
  let slot := coefficientSlot (q := q) word
  let d : Fin (2 ^ q) := ⟨word.val % 2 ^ q, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  have hDiv : i.val / P.width = word.val := by rw [h]; exact block_address_div word bit
  have hMod : i.val % P.width = bit.val := by rw [h]; exact block_address_mod word bit
  have hRoute : projectedChartScaleRoute q m i.val =
      if bit.val < 2 ^ q then .copy (slot.val * projectedChartWorkerWidth q + (d.val * 2 ^
        q + bit.val))
      else if bit.val < 2 * 2 ^ q then .constant ((projectedChartScale m slot.val).testBit
        (bit.val - 2 ^ q))
      else .constant false := by
    unfold projectedChartScaleRoute
    change (if i.val % P.width < 2 ^ q then AddressedGate.copy
      (i.val / P.width / 2 ^ q * projectedChartWorkerWidth q +
        (i.val / P.width % 2 ^ q * 2 ^ q + i.val % P.width))
      else if i.val % P.width < 2 * 2 ^ q then
        .constant ((projectedChartScale m (i.val / P.width / 2 ^ q)).testBit (i.val %
          P.width - 2 ^ q))
      else .constant false) = _
    rw [hDiv, hMod]
    rfl
  rw [hRoute]
  change _ = P.packBlocks (scaleInputs m p) i
  simp only [LayerSchedule.packBlocks, hDiv, hMod]
  change _ = if h : bit.val < 2 * 2 ^ q then carryInputs (modularBit ((p slot).coeff d.val))
      (modularBit ((projectedChartScale m slot.val : ℕ) : Word q)) ⟨bit.val, h⟩
    else false
  by_cases hb : bit.val < 2 ^ q
  · have hTwo : bit.val < 2 * 2 ^ q := by omega
    rw [ite_eq_left hb, dite_eq_left hTwo, AddressedGate.eval, carryInputs, dite_eq_left hb]
    exact hCoeff slot d ⟨bit.val, hb⟩
  · rw [ite_eq_right hb]
    by_cases hTwo : bit.val < 2 * 2 ^ q
    · rw [ite_eq_left hTwo, dite_eq_left hTwo, AddressedGate.eval, carryInputs, dite_eq_right hb]
      exact (modularBit_natCast (projectedChartScale m slot.val) ⟨bit.val - 2 ^ q, by omega⟩).symm
    · rw [ite_eq_right hTwo, dite_eq_right hTwo, AddressedGate.eval]

/-- The final contiguous bank multiplies each Hasse coefficient by the prescribed chart scale. -/
theorem projectedChartScaleSchedule_eval {source : LayerSchedule} {q coords m : ℕ}
    (input : Fin source.literalCount → Bool) (p : Fin coords → Polynomial (Word q))
    (hCoeff : ∀ (slot : Fin coords) (d b : Fin (2 ^ q)),
      source.contents input source.depth
        (slot.val * projectedChartWorkerWidth q + (polynomialPrefixAddress d b).val) =
      modularBit ((p slot).coeff d.val) b)
    (slot : Fin coords) (d b : Fin (2 ^ q)) :
    (projectedChartScaleSchedule source q coords m).circuit.eval input
      (projectedChartPortAddress slot d b) =
      modularBit ((p slot).coeff d.val * ((projectedChartScale m slot.val : ℕ) : Word q)) b := by
  let P := productSchedule q
  let B := projectedChartScaleBank source q coords m
  let word : Fin (coords * 2 ^ q) := ⟨slot.val * 2 ^ q + d.val, block_address_lt slot d⟩
  let bit := b.castLE P.resultCount_le
  have hAddress : (projectedChartPortAddress slot d b).val = word.val * 2 ^ q + b.val := by
    change slot.val * (2 ^ q * 2 ^ q) + (d.val * 2 ^ q + b.val) =
      (slot.val * 2 ^ q + d.val) * 2 ^ q + b.val
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents]
  change (projectedChartScaleGather q (projectedChartPortAddress slot d b).val).eval
    (B.contents input B.depth) = _
  rw [projectedChartScaleGather, hAddress, block_address_div word b, block_address_mod word b,
    AddressedGate.eval, LayerSchedule.routeInto_contents, projectedChartScaleRoute_pack
      input p hCoeff]
  change (P.replicate (coords * 2 ^ q)).contents (P.packBlocks (scaleInputs m p)) P.depth
    (word.val * P.width + bit.val) = _
  refine (P.replicate_contents (scaleInputs m p) P.depth word bit).trans
    ((P.eval_eq_contents (scaleInputs m p word) b).symm.trans ?_)
  have hSlot : coefficientSlot (q := q) word = slot := Fin.ext (block_address_div slot d)
  have hDegree : word.val % 2 ^ q = d.val := block_address_mod slot d
  unfold scaleInputs
  rw [hSlot, hDegree]
  exact productSchedule_eval _ _ _

/-- Scaling and gathering preserve the coordinate layout under address queries. -/
theorem projectedChartScaleSchedule_directory {source : List Bool → LayerSchedule}
    (hs : LayerDirectory source) {q coords m : List Bool → ℕ}
    (hq : UnaryFn q) (hCoords : DirectoryNat coords) (hm : DirectoryNat m) :
    LayerDirectory (fun x => projectedChartScaleSchedule (source x) (q x) (coords x) (m x)) := by
  let N := DirectoryNat.twoPow hq
  let W := DirectoryNat.twoPow (((UnaryFn.const 6).mul hq).add (UnaryFn.const 6))
  let P := productDirectory hq
  have bank : LayerDirectory (fun x => projectedChartScaleBank (source x) (q x) (coords x)
    (m x)) := by
    apply hs.routeInto (P.replicate (hCoords.mul N))
    intro packet _ wire hp _ hi
    let n := N.comp hp
    let p := P.width.comp hp
    let word := hi.div p
    let slot := word.div n
    let degree := word.mod n
    let bit := hi.mod p
    let one := DirectoryNat.constant 1
    let scale := DirectoryNat.branch (slot.eq (DirectoryNat.constant 0)) ((hm.comp hp).add one) one
    exact .branch (bit.lt n) (.copy (((slot.mul (W.comp hp))).add ((degree.mul n).add bit)))
      (.branch (bit.lt ((DirectoryNat.constant 2).mul n)) (.literal (scale.testBit (bit.sub n)))
        (DirectoryGate.constant false))
  apply bank.routeInto (LayerDirectory.source (hCoords.mul (N.mul N)))
  intro packet _ wire hp _ hi
  let n := N.comp hp
  exact .copy (((hi.div n).mul (P.width.comp hp)).add (hi.mod n))

end RelativizedClasses
