import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Dispatch.Read
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.NatDivision

/-! # Fill the unused real-root slots with the fraction zero over one

The selected split arm leaves each unused record slot with all bits zero, which is not a valid
fraction record since its denominator is zero. Two routing layers set the low denominator bit
of every unused slot, using the presence flag at the start of each record. Every slot then holds
a fraction record, and an unused slot holds `0 / 1`.
-/

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Keep the dispatch output and append the negated presence flag of every slot. -/
def neffRealFillFlagRoute (q cap wire : ℕ) : AddressedGate :=
  let n := neffProjectionDispatchOutputWidth q cap
  if wire < n then .copy wire else .neg (2 ^ q + (wire - n) * neffRealSplitRecordWidth q)

/-- Set the low denominator bit of each slot whose presence flag is clear. -/
def neffRealFillRoute (q cap wire : ℕ) : AddressedGate :=
  let n := neffProjectionDispatchOutputWidth q cap
  let W := neffRealSplitRecordWidth q
  if 2 ^ q ≤ wire then
    if (wire - 2 ^ q) % W = 1 + 2 * 2 ^ q then .disj wire (n + (wire - 2 ^ q) / W)
    else .copy wire
  else .copy wire

/-- The two filling layers after the dispatch output. -/
abbrev neffRealFill (source : LayerSchedule) (q cap : ℕ) : LayerSchedule :=
  let n := neffProjectionDispatchOutputWidth q cap
  (source.routeInto (bitSource (n + cap)) (neffRealFillFlagRoute q cap)).routeInto (bitSource n)
    (neffRealFillRoute q cap)

/-- Both filling layers have compact addresses. -/
theorem neffRealFill_directory {source : List Bool → LayerSchedule} (hs : LayerDirectory source)
    {q cap : List Bool → ℕ} (hq : UnaryFn q) (hc : DirectoryNat cap) :
    LayerDirectory (fun x => neffRealFill (source x) (q x) (cap x)) := by
  let word := DirectoryNat.twoPow hq
  let record := (DirectoryNat.constant 1).add ((DirectoryNat.constant 3).mul word)
  let N := word.add (hc.mul record)
  have hFlags : LayerDirectory (fun x => (source x).routeInto
      (bitSource (neffProjectionDispatchOutputWidth (q x) (cap x) + cap x))
      (neffRealFillFlagRoute (q x) (cap x))) := by
    apply hs.routeInto (LayerDirectory.source (N.add hc))
    intro shape layer wire hShape _ hWire
    let n := N.comp hShape
    exact .branch (hWire.lt n) (.copy hWire)
      (.neg ((word.comp hShape).add ((hWire.sub n).mul (record.comp hShape))))
  apply hFlags.routeInto (LayerDirectory.source N)
  intro shape layer wire hShape _ hWire
  let w := word.comp hShape
  let W := record.comp hShape
  let n := N.comp hShape
  let offset := hWire.sub w
  exact .branch (w.le hWire)
    (.branch ((offset.mod W).eq ((DirectoryNat.constant 1).add
        ((DirectoryNat.constant 2).mul w)))
      (.disj hWire (n.add (offset.div W))) (.copy hWire))
    (.copy hWire)

/-- A routed source bank holds the routed bit at each of its addresses. -/
private theorem routeSource_read (S : LayerSchedule) (M : ℕ) (r : ℕ → AddressedGate)
    (input : Fin S.literalCount → Bool) (w : ℕ) (hw : w < M) :
    (S.routeInto (bitSource M) r).contents input (S.routeInto (bitSource M) r).depth w =
      (r w).eval (S.contents input S.depth) := by
  rw [LayerSchedule.routeInto_contents]
  exact bitSource_contents (fun i : Fin M => (r i.val).eval (S.contents input S.depth)) ⟨w, hw⟩

/-- The fraction `0 / 1` used for unused slots. -/
def neffRealFillZero : GaussianFraction := GaussianFraction.ofInt 0 0

private theorem zeroRecord_bit {q : ℕ} (part : Fin 3) (bit : Fin (2 ^ q)) :
    gaussianFractionRecordBits (q := q) neffRealFillZero
      ⟨part.val * 2 ^ q + bit.val, block_address_lt part bit⟩ =
      decide (part.val = 2 ∧ bit.val = 0) := by
  rw [gaussianFractionRecordBits_at]
  have hone : (1 : ℕ) < 2 ^ (2 ^ q) := Nat.one_lt_two_pow (Nat.two_pow_pos q).ne'
  obtain ⟨p, hp⟩ := part
  interval_cases p
  · simp [neffRealFillZero, gaussianFractionInputWord, GaussianFraction.ofInt, modularBit]
  · simp [neffRealFillZero, gaussianFractionInputWord, GaussianFraction.ofInt, modularBit]
  · simp only [neffRealFillZero, gaussianFractionInputWord, GaussianFraction.ofInt, modularBit,
      Nat.cast_one, Int.cast_one, true_and]
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hone]
    by_cases hb : bit.val = 0
    · simp [hb]
    · have h1 : Nat.testBit 1 bit.val = false := by
        cases h : Nat.testBit 1 bit.val
        · rfl
        · exact absurd (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h) hb
      simp [h1, hb]

/-- After filling, every slot of the dispatch output holds a fraction record: the listed value
in a used slot, and `0 / 1` in an unused one. -/
theorem neffRealFill_read {q cap : ℕ} (S : LayerSchedule) (input : Fin S.literalCount → Bool)
    (values : List GaussianFraction)
    (hRows : ∀ (row : Fin cap) (bit : Fin (neffRealSplitRecordWidth q)),
      S.contents input S.depth (2 ^ q + (row.val * neffRealSplitRecordWidth q + bit.val)) =
        neffRealSplitRecordBit values[row.val]? bit)
    (row : Fin cap) (part : Fin 3) (bit : Fin (2 ^ q)) :
    let F := neffRealFill S q cap
    F.contents input F.depth
      (2 ^ q + 1 + row.val * neffRealSplitRecordWidth q + (part.val * 2 ^ q + bit.val)) =
      gaussianFractionRecordBits (values.getD row.val neffRealFillZero)
        ⟨part.val * 2 ^ q + bit.val, block_address_lt part bit⟩ := by
  intro F
  let n := neffProjectionDispatchOutputWidth q cap
  let W := neffRealSplitRecordWidth q
  let G := S.routeInto (bitSource (n + cap)) (neffRealFillFlagRoute q cap)
  let k := part.val * 2 ^ q + bit.val
  have hk : k < 3 * 2 ^ q := block_address_lt part bit
  let wire := 2 ^ q + 1 + row.val * W + k
  have hRow : row.val * W + (k + 1) < cap * W := by
    have h := block_address_lt row (⟨k + 1, by change k + 1 < 1 + 3 * 2 ^ q; omega⟩ :
      Fin W)
    exact h
  have hWire : wire < n := by
    change 2 ^ q + 1 + row.val * W + k < 2 ^ q + cap * W
    omega
  have hWire' : wire = 2 ^ q + (row.val * W + (k + 1)) := by
    change 2 ^ q + 1 + row.val * W + k = _
    omega
  -- the slot's record bit and its flag, read in the dispatch output
  let slot : Fin W := ⟨k + 1, by change k + 1 < 1 + 3 * 2 ^ q; omega⟩
  let flag : Fin W := ⟨0, by change 0 < 1 + 3 * 2 ^ q; omega⟩
  have hBit := hRows row slot
  have hFlag := hRows row flag
  have hFlagAddr : 2 ^ q + row.val * W < n := by
    change 2 ^ q + row.val * W < 2 ^ q + cap * W
    have := block_address_lt row flag
    simp only [flag, Nat.add_zero] at this
    omega
  -- the first layer copies the output and appends the negated flags
  have hG (j : ℕ) (hj : j < n) : G.contents input G.depth j = S.contents input S.depth j := by
    rw [routeSource_read S (n + cap) _ input j (by omega)]
    simp only [neffRealFillFlagRoute, n, ite_eq_left hj, AddressedGate.eval]
  have hGflag : G.contents input G.depth (n + row.val) =
      !(S.contents input S.depth (2 ^ q + row.val * W)) := by
    rw [routeSource_read S (n + cap) _ input (n + row.val) (by omega)]
    simp only [neffRealFillFlagRoute, AddressedGate.eval]
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  change (G.routeInto (bitSource n) (neffRealFillRoute q cap)).contents input _ wire = _
  rw [routeSource_read G n _ input wire hWire]
  have hOffset : (wire - 2 ^ q) % W = k + 1 := by
    rw [hWire', Nat.add_sub_cancel_left, Nat.mul_comm, Nat.mul_add_mod,
      Nat.mod_eq_of_lt slot.isLt]
  have hDiv : (wire - 2 ^ q) / W = row.val := by
    rw [hWire', Nat.add_sub_cancel_left]
    exact block_address_div row slot
  have hO : (wire - 2 ^ q) % neffRealSplitRecordWidth q = k + 1 := hOffset
  have hD : (wire - 2 ^ q) / neffRealSplitRecordWidth q = row.val := hDiv
  have hGf : G.contents input G.depth (neffProjectionDispatchOutputWidth q cap + row.val) =
      !(S.contents input S.depth (2 ^ q + row.val * W)) := hGflag
  have hFlagRead : S.contents input S.depth (2 ^ q + row.val * W) =
      neffRealSplitRecordBit values[row.val]? flag := by
    simpa only [flag, Nat.add_zero] using hFlag
  have hBitRead : S.contents input S.depth wire = neffRealSplitRecordBit values[row.val]? slot := by
    rw [hWire']
    exact hBit
  by_cases hUsed : row.val < values.length
  · -- a used slot: the record is copied unchanged
    have hSome : values[row.val]? = some values[row.val] := List.getElem?_eq_getElem hUsed
    rw [List.getD_eq_getElem _ _ hUsed]
    have hRecord : S.contents input S.depth wire =
        gaussianFractionRecordBits values[row.val] ⟨k, hk⟩ := by
      rw [hBitRead, hSome]
      simp only [neffRealSplitRecordBit, slot, Nat.add_one_ne_zero, dite_false,
        Nat.add_sub_cancel]
    have hPresent : S.contents input S.depth (2 ^ q + row.val * W) = true := by
      rw [hFlagRead, hSome]
      simp [neffRealSplitRecordBit, flag]
    unfold neffRealFillRoute
    simp only [ite_eq_left (show 2 ^ q ≤ wire by omega), hO]
    by_cases hLow : k + 1 = 1 + 2 * 2 ^ q
    · rw [ite_eq_left hLow, AddressedGate.eval, hG wire hWire, hD, hGf, hPresent, hRecord]
      simp
      rfl
    · rw [ite_eq_right hLow, AddressedGate.eval, hG wire hWire, hRecord]
  · -- an unused slot: all bits are zero, except the low denominator bit
    have hNone : values[row.val]? = none := List.getElem?_eq_none (by omega)
    rw [List.getD_eq_default _ _ (by omega), zeroRecord_bit]
    have hZero : S.contents input S.depth wire = false := by
      rw [hBitRead, hNone]
      rfl
    have hAbsent : S.contents input S.depth (2 ^ q + row.val * W) = false := by
      rw [hFlagRead, hNone]
      rfl
    unfold neffRealFillRoute
    simp only [ite_eq_left (show 2 ^ q ≤ wire by omega), hO]
    by_cases hLow : k + 1 = 1 + 2 * 2 ^ q
    · rw [ite_eq_left hLow, AddressedGate.eval, hG wire hWire, hD, hGf, hAbsent, hZero]
      have hpart : part.val = 2 ∧ bit.val = 0 := by
        have hb := bit.isLt
        have hp := part.isLt
        change part.val * 2 ^ q + bit.val + 1 = 1 + 2 * 2 ^ q at hLow
        have h2 : part.val = 2 := by
          rcases Nat.lt_or_ge part.val 2 with h | h
          · have : part.val * 2 ^ q ≤ 1 * 2 ^ q := Nat.mul_le_mul_right _ (by omega)
            omega
          · omega
        refine ⟨h2, ?_⟩
        rw [h2] at hLow
        omega
      simp [hpart]
    · rw [ite_eq_right hLow, AddressedGate.eval, hG wire hWire, hZero]
      have hpart : ¬(part.val = 2 ∧ bit.val = 0) := by
        rintro ⟨h2, h0⟩
        apply hLow
        change part.val * 2 ^ q + bit.val + 1 = 1 + 2 * 2 ^ q
        rw [h2, h0]
        omega
      rw [decide_eq_false hpart]

end RelativizedClasses
