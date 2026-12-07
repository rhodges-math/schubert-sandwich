import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.Chart.HasseResources
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ScheduleFamilyInputAt
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RegisterBanks

/-! # Independent chart Hasse circuits with the denominator in slot zero -/

namespace RelativizedClasses

open Complexity

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The denominator differentiates once more than the retained coordinates. -/
def projectedChartOrder (m slot : ℕ) : ℕ := if slot = 0 then m + 1 else m

/-- Each circuit reserves the same number of wires for either derivative order. -/
abbrev projectedChartWorkerWidth (q : ℕ) : ℕ := 2 ^ (6 * q + 6)

/-- The coefficient format uses one word per dense exponent. -/
abbrev projectedChartPrefix (q : ℕ) : ℕ := 2 ^ q * 2 ^ q

/-- Padding one prefix to the circuit frame can always preserve its input bits. -/
theorem projectedChartPrefix_le_workerWidth (q : ℕ) :
    projectedChartPrefix q ≤ projectedChartWorkerWidth q := by
  unfold projectedChartPrefix projectedChartWorkerWidth
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Both chart orders fit in the common circuit frame. -/
abbrev projectedChartHasseArm (q count base m width slot : ℕ) : LayerSchedule :=
  (chartRadixHasseSchedule q count base (projectedChartOrder m slot) width).zeroExtend
    (projectedChartWorkerWidth q) (chartRadixHasseSchedule_width_le q count base _ width)

private theorem projectedChartHasseArm_depth (q count base m width slot : ℕ) :
    (projectedChartHasseArm q count base m width slot).depth =
      (chartRadixHasseSchedule q count base m width).depth := by
  change (chartRadixHasseSchedule q count base (projectedChartOrder m slot) width).depth = _
  rw [chartRadixHasseSchedule_depth]

/-- Use one independently indexed Hasse circuit for each coordinate. -/
abbrev projectedChartHasseFamily (q coords count base m width : ℕ) : LayerSchedule :=
  parallelScheduleFamily (projectedChartHasseArm q count base m width) coords
    (projectedChartWorkerWidth q) (chartRadixHasseSchedule q count base m width).depth

/-- A circuit's literal prefix reads the corresponding contiguous incoming coordinate. -/
def projectedChartHasseLoad (q wire : ℕ) : AddressedGate :=
  let slot := wire / projectedChartWorkerWidth q
  let offset := wire % projectedChartWorkerWidth q
  if offset < projectedChartPrefix q then .copy (slot * projectedChartPrefix q + offset)
  else .constant false

/-- The chart circuit starts at the already projected polynomial bank. -/
abbrev projectedChartHassePort (q coords count base m width : ℕ) : LayerSchedule :=
  (bitSource (coords * projectedChartPrefix q)).routeInto
    (projectedChartHasseFamily q coords count base m width) (projectedChartHasseLoad q)

/-- Pack all coordinate inputs in their existing order with no padding between prefixes. -/
def projectedChartPortInputs {q coords : ℕ} (p : Fin coords → Polynomial (Word q)) :
    Fin (coords * projectedChartPrefix q) → Bool :=
  (bitSource (projectedChartPrefix q)).packBlocks (fun slot => polynomialPrefixBits (p slot))

private theorem projectedChartHasseLoad_pack {q coords count base m width : ℕ}
    (p : Fin coords → Polynomial (Word q)) :
    let F := projectedChartHasseFamily q coords count base m width
    let source := bitSource (coords * projectedChartPrefix q)
    let input := projectedChartPortInputs p
    (fun i : Fin F.literalCount => (projectedChartHasseLoad q i.val).eval (source.contents
      input 0)) =
      parallelScheduleInputs (family := projectedChartHasseArm q count base m width)
        (width := projectedChartWorkerWidth q) (fun i => polynomialPrefixBits (p i)) := by
  intro F source input
  funext i
  obtain ⟨slot, offset, h⟩ := exists_block_address i
  have he : i = ⟨slot.val * projectedChartWorkerWidth q + offset.val,
    block_address_lt slot offset⟩ := Fin.ext h
  let f := projectedChartHasseArm q count base m width
  have hs (j : Fin coords) : (f j.val).width = projectedChartWorkerWidth q := rfl
  have hd (j : Fin coords) : (f j.val).depth = (chartRadixHasseSchedule q count base m
    width).depth :=
    projectedChartHasseArm_depth q count base m width j.val
  have hPacked := parallelScheduleInputs_at (family := f) hs hd
    (fun j => polynomialPrefixBits (p j)) slot offset
  rw [he, hPacked]
  unfold projectedChartHasseLoad
  have hDiv : (slot.val * projectedChartWorkerWidth q + offset.val) /
      projectedChartWorkerWidth q = slot.val := block_address_div slot offset
  have hMod : (slot.val * projectedChartWorkerWidth q + offset.val) %
      projectedChartWorkerWidth q = offset.val := block_address_mod slot offset
  change (if (slot.val * projectedChartWorkerWidth q + offset.val) % projectedChartWorkerWidth q <
      projectedChartPrefix q then AddressedGate.copy
        (((slot.val * projectedChartWorkerWidth q + offset.val) / projectedChartWorkerWidth q) *
          projectedChartPrefix q + (slot.val * projectedChartWorkerWidth q + offset.val) %
            projectedChartWorkerWidth q)
      else .constant false).eval (source.contents input 0) =
    if h : offset.val < projectedChartPrefix q then polynomialPrefixBits (p slot) ⟨offset.val, h⟩
    else false
  rw [hDiv, hMod]
  by_cases hl : offset.val < projectedChartPrefix q
  · rw [ite_eq_left hl, AddressedGate.eval, dite_eq_left hl]
    let bit : Fin (projectedChartPrefix q) := ⟨offset.val, hl⟩
    let address : Fin (coords * projectedChartPrefix q) :=
      ⟨slot.val * projectedChartPrefix q + bit.val, block_address_lt slot bit⟩
    refine (bitSource_contents input address).trans ?_
    change (bitSource _).packBlocks (fun j => polynomialPrefixBits (p j)) address = _
    simp only [LayerSchedule.packBlocks, address, block_address_div slot bit,
      block_address_mod slot bit,
      dite_eq_left bit.isLt]
    rfl
  · rw [ite_eq_right hl, AddressedGate.eval, dite_eq_right hl]

/-- Each padded circuit computes its Hasse derivative on the original coordinate prefix. -/
theorem projectedChartHassePort_contents {q coords count base m width : ℕ}
    (p : Fin coords → Polynomial (Word q)) (slot : Fin coords) (wire : Fin (projectedChartPrefix
      q)) :
    let S := projectedChartHassePort q coords count base m width
    S.contents (projectedChartPortInputs p) S.depth
      (slot.val * projectedChartWorkerWidth q + wire.val) =
    (chartRadixHasseSchedule q count base (projectedChartOrder m slot.val) width).circuit.eval
      (polynomialPrefixBits (p slot)) wire := by
  intro S
  rw [LayerSchedule.routeInto_contents, projectedChartHasseLoad_pack (count := count)
    (base := base) (m := m) (width := width) p]
  let bit := wire.castLE (projectedChartPrefix_le_workerWidth q)
  let H := chartRadixHasseSchedule q count base (projectedChartOrder m slot.val) width
  let D := (chartRadixHasseSchedule q count base m width).depth
  have hFamily := parallelScheduleFamily_contents (family := projectedChartHasseArm q count
    base m width)
    (fun j : Fin coords => rfl) (fun j : Fin coords =>
      projectedChartHasseArm_depth q count base m width j.val)
    (fun j => polynomialPrefixBits (p j)) D slot bit
  have hDepth : H.depth = D := projectedChartHasseArm_depth q count base m width slot.val
  refine hFamily.trans ?_
  change (H.zeroExtend (projectedChartWorkerWidth q) _).contents
    (polynomialPrefixBits (p slot)) D wire.val = _
  rw [LayerSchedule.contents_zeroExtend, ← hDepth]
  exact (H.eval_eq_contents (polynomialPrefixBits (p slot)) wire).symm

/-- The two derivative orders are selected by the compact coordinate slot address. -/
theorem projectedChartHassePort_directory {q coords count base m width : List Bool → ℕ}
    (hq : UnaryFn q) (hc : DirectoryNat coords) (hn : DirectoryNat count)
    (hb : DirectoryNat base) (hm : DirectoryNat m) (hw : DirectoryNat width) :
    LayerDirectory (fun x => projectedChartHassePort (q x) (coords x) (count x) (base x) (m x)
      (width x)) := by
  let N := DirectoryNat.twoPow hq
  let cells := N.mul N
  let H := chartRadixHasseSchedule_directory hq hn hb hm hw
  let W := DirectoryNat.twoPow (((UnaryFn.const 6).mul hq).add (UnaryFn.const 6))
  have arms : LayerDirectory (fun x => projectedChartHasseFamily (q x) (coords x)
      (count x) (base x) (m x) (width x)) := by
    apply parallelScheduleFamilyDirectory hc W H.depth
    intro packet slot layer wire hp hs hl hi
    let order := DirectoryNat.branch (hs.eq (DirectoryNat.constant 0))
      ((hm.comp hp).add (DirectoryNat.constant 1)) (hm.comp hp)
    let chosen := chartRadixHasseSchedule_directory (hq.comp hp) (hn.comp hp) (hb.comp hp)
      order (hw.comp hp)
    exact (chosen.zeroExtend (W.comp hp) (fun _ => chartRadixHasseSchedule_width_le _ _ _ _
      _)).router
      id_mem_FP hl hi
  apply (LayerDirectory.source (hc.mul cells)).routeInto arms
  intro packet _ wire hp _ hi
  let w := W.comp hp
  let p := cells.comp hp
  let offset := hi.mod w
  exact .branch (offset.lt p) (.copy (((hi.div w).mul p).add offset)) (DirectoryGate.constant false)

end RelativizedClasses
