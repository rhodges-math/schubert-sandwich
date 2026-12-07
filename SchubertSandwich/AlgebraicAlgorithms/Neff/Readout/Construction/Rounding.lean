import SchubertSandwich.AlgebraicAlgorithms.Algebra.DyadicOutputDirectory
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.FractionRecords
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Moments.SylvesterGramPencilBank

/-! # Read the compacted fraction records into the final rounding bank -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Read the numerator for this coordinate, or its shared denominator. -/
def neffRoundingOperand (q base stride row bit : ℕ) : AddressedGate :=
  let N := 2 ^ q
  let recordBase := base + row / 2 * stride
  if bit < N then .copy (recordBase + (row % 2 * N + bit))
  else if bit < 2 * N then .copy (recordBase + (2 * N + (bit - N)))
  else .constant false

/-- A pair of adjacent rounding rows consumes one Gaussian fraction record. -/
def neffRoundingRoute (q width precision base stride wire : ℕ) : AddressedGate :=
  let W := (dyadicSignedOutputSchedule q width (precision + 2)).width
  neffRoundingOperand q base stride (wire / W) (wire % W)

/-- The output bits are the signed dyadic coordinates, with root order preserved. -/
abbrev neffRoundingBank (source : LayerSchedule) (q width precision count bits base stride : ℕ) :
    LayerSchedule :=
  source.routeInto (dyadicOutputArray q width precision count bits)
    (neffRoundingRoute q width precision base stride)

private theorem neffRoundingRoute_pack {q width precision count base stride : ℕ}
    (read : ℕ → Bool) (roots : Fin count → GaussianFraction)
    (hRead : ∀ i (part : Fin 3) (bit : Fin (2 ^ q)),
      read (base + i.val * stride + (part.val * 2 ^ q + bit.val)) =
        gaussianFractionRecordBits (roots i) ⟨part.val * 2 ^ q + bit.val, block_address_lt
          part bit⟩) :
    (fun wire : Fin (dyadicOutputBank q width precision count).literalCount =>
      (neffRoundingRoute q width precision base stride wire.val).eval read) =
        dyadicOutputInputs roots := by
  funext wire
  let S := dyadicSignedOutputSchedule q width (precision + 2)
  obtain ⟨row, bit, addr⟩ := exists_block_address (show Fin (2 * count * S.width) from wire)
  have he : wire = ⟨row.val * S.width + bit.val, block_address_lt row bit⟩ := Fin.ext addr
  let rootOf (r : Fin (2 * count)) : Fin count := ⟨r.val / 2,
    (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa only [Nat.mul_comm] using r.isLt)⟩
  let i := rootOf row
  let imag := decide (row.val % 2 = 1)
  have hm : row.val % 2 < 2 := Nat.mod_lt _ (by decide)
  rw [he]
  change (neffRoundingRoute q width precision base stride _).eval read =
    S.packBlocks (fun row' =>
      carryInputs
        (modularBit (rootFractionNumerator (roots (rootOf row')) (decide (row'.val % 2
          = 1)) : Word q))
        (modularBit ((roots (rootOf row')).denominator : Word q))) _
  rw [S.packBlocks_at]
  change (neffRoundingOperand q base stride ((row.val * S.width + bit.val) / S.width)
    ((row.val * S.width + bit.val) % S.width)).eval read = _
  rw [block_address_div row bit, block_address_mod row bit]
  change (neffRoundingOperand q base stride row.val bit.val).eval read =
    if hit : bit.val < 2 * 2 ^ q then
      carryInputs (modularBit (rootFractionNumerator (roots i) imag : Word q))
        (modularBit ((roots i).denominator : Word q)) ⟨bit.val, hit⟩
    else false
  unfold neffRoundingOperand
  by_cases hl : bit.val < 2 ^ q
  · have ht : bit.val < 2 * 2 ^ q := by omega
    rw [ite_eq_left hl, dite_eq_left ht, AddressedGate.eval]
    let b : Fin (2 ^ q) := ⟨bit.val, hl⟩
    have hf := hRead i ⟨row.val % 2, hm.trans (by decide)⟩ b
    rw [gaussianFractionRecordBits_at] at hf
    have hs : row.val % 2 = 0 ∨ row.val % 2 = 1 := by omega
    rcases hs with hs | hs
    · simpa [i, rootOf, b, imag, hs, gaussianFractionInputWord, rootFractionNumerator, carryInputs,
      hl] using hf
    · simpa [i, rootOf, b, imag, hs, gaussianFractionInputWord, rootFractionNumerator, carryInputs,
      hl] using hf
  · rw [ite_eq_right hl]
    by_cases ht : bit.val < 2 * 2 ^ q
    · rw [ite_eq_left ht, dite_eq_left ht, AddressedGate.eval]
      let b : Fin (2 ^ q) := ⟨bit.val - 2 ^ q, by omega⟩
      have hf := hRead i 2 b
      rw [gaussianFractionRecordBits_at] at hf
      simpa [i, rootOf, b, gaussianFractionInputWord, carryInputs, hl, Int.cast_natCast] using hf
    · rw [ite_eq_right ht, dite_eq_right ht, AddressedGate.eval]

/-- Every output bit is computed from the corresponding record by exact rational floor. -/
theorem neffRoundingBank_bit {q width precision count bits base stride : ℕ}
    (hwidth : fixedScaleDivisionCapacity (width + 1) width < 2 ^ q)
    (hp : precision + 2 ≤ width) (hbits : bits ≤ 2 ^ q)
    (source : LayerSchedule) (input : Fin source.literalCount → Bool)
    (roots : Fin count → GaussianFraction)
    (hRead : ∀ i (part : Fin 3) (bit : Fin (2 ^ q)),
      source.contents input source.depth (base + i.val * stride + (part.val * 2 ^ q + bit.val)) =
        gaussianFractionRecordBits (roots i) ⟨part.val * 2 ^ q + bit.val, block_address_lt
          part bit⟩)
    (hden : ∀ i, (roots i).denominator ≤ 2 ^ width)
    (hnum : ∀ i imag, |(rootFractionNumerator (roots i) imag : ℝ)| ≤ 2 ^ (width - (precision + 2)))
    (hresult : ∀ i imag, signedWordFits (2 ^ q) ((roots i).value.dyadicNumerators precision
      |>.coordinate imag))
    (i : Fin count) (imag : Bool) (bit : Fin (bits + 1)) :
    let S := neffRoundingBank source q width precision count bits base stride
    S.contents input S.depth ((dyadicCoordinateRow i imag).val * (bits + 1) + bit.val) =
      ((roots i).value.dyadicNumerators precision).bit imag bit.val := by
  intro S
  let T := dyadicOutputArray q width precision count bits
  let j : Fin T.resultCount :=
    ⟨(dyadicCoordinateRow i imag).val * (bits + 1) + bit.val, block_address_lt (dyadicCoordinateRow
      i imag) bit⟩
  change (source.routeInto T (neffRoundingRoute q width precision base stride)).contents input
    S.depth j.val = _
  rw [LayerSchedule.routeInto_contents, neffRoundingRoute_pack _ roots hRead,
    ← T.eval_eq_contents _ j]
  exact dyadicOutputArray_eval hwidth hp hbits roots hden hnum hresult i imag bit

/-- All input addresses and the final output address are computed uniformly. -/
theorem neffRoundingBank_directory {source : List Bool → LayerSchedule}
    {q width precision count bits base stride : List Bool → ℕ}
    (hsource : LayerDirectory source) (hq : UnaryFn q) (hw : DirectoryNat width) (hp : DirectoryNat
      precision)
    (hc : DirectoryNat count) (hb : DirectoryNat bits) (hbase : DirectoryNat base)
      (hs : DirectoryNat stride) :
    LayerDirectory (fun x => neffRoundingBank (source x) (q x) (width x) (precision x)
      (count x) (bits x) (base x) (stride x)) := by
  apply hsource.routeInto (dyadicOutputDirectory hq hw hp hc hb)
  intro shape layer wire hShape _ hWire
  let N := DirectoryNat.twoPow (hq.comp hShape)
  let W := (dyadicSignedOutputDirectory hq hw (hp.add (.constant 2))).width.comp hShape
  let row := hWire.div W
  let bit := hWire.mod W
  let two := DirectoryNat.constant 2
  let base' := (hbase.comp hShape).add ((row.div two).mul (hs.comp hShape))
  let den := two.mul N
  exact .branch (bit.lt N) (.copy (base'.add (((row.mod two).mul N).add bit)))
    (.branch (bit.lt den) (.copy (base'.add (den.add (bit.sub N)))) (.constant false))

end RelativizedClasses
