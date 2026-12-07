import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.TestBank.Layout
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.TestBank.Derivative

/-! # Preserve the parameter and denominator through the sampling arithmetic -/

namespace RelativizedClasses

open scoped Polynomial
private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The first stage has the exact substitution outputs and two intact coefficient prefixes. -/
theorem samplingTestChartFrame_reads {source : LayerSchedule} {q n base degree : ℕ}
    {atom : ℕ → ℕ → ℕ → AddressedGate} {coord : ℕ → ℕ → AddressedGate}
    {parameter : ℕ → AddressedGate} (input : Fin source.literalCount → Bool)
    (coefficients : ℕ → ℕ → (Word q)[X]) (coordinates : ℕ → (Word q)[X])
    (p : Fin (2 ^ q * 2 ^ q) → Bool)
    (ha : ∀ (row term : Fin (2 ^ q)) (bit : Fin (2 ^ q * 2 ^ q)),
      (atom row.val term.val bit.val).eval (source.contents input source.depth) =
        polynomialPrefixBits (coefficients row.val term.val) bit)
    (hc : ∀ (i : Fin (n + 1)) (bit : Fin (2 ^ q * 2 ^ q)),
      (coord i.val bit.val).eval (source.contents input source.depth) =
        polynomialPrefixBits (coordinates i.val) bit)
    (hp : ∀ bit : Fin (2 ^ q * 2 ^ q), (parameter bit.val).eval (source.contents input source.depth)
      = p bit) :
    let C := chartSubstitutionSchedule q n base degree
    let F := samplingTestChartFrame source q n base degree atom coord parameter
    (∀ wire : Fin C.width, F.contents input F.depth wire.val =
      C.contents (chartSubstitutionInputs coefficients coordinates) C.depth wire.val) ∧
    (∀ bit : Fin (2 ^ q * 2 ^ q), F.contents input F.depth (C.width + bit.val) = p bit) ∧
    (∀ bit : Fin (2 ^ q * 2 ^ q), F.contents input F.depth (C.width + (2 ^ q * 2 ^ q + bit.val)) =
      polynomialPrefixBits (coordinates 0) bit) := by
  intro C F
  let W := 2 ^ q * 2 ^ q
  let read := source.contents input source.depth
  let hold (w : Fin (2 * W)) := (samplingTestHold q parameter coord w.val).eval read
  let args := chartSubstitutionInputs (n := n) coefficients coordinates
  have hFrame : F.contents input F.depth =
      (C.carryAlong (2 * W)).contents (C.carryInputs args hold) C.depth := by
    change (source.routeInto (C.carryAlong (2 * W))
      (C.carryRoute (samplingChartInputRoute q atom coord) (samplingTestHold q parameter
        coord))).contents
        input F.depth = _
    rw [LayerSchedule.routeCarryAlong_contents, samplingChartInputRoute_pack read atom
      coord _ _ ha hc]
  rw [hFrame]
  refine ⟨fun wire => C.carryAlong_core args hold wire.isLt, ?_, ?_⟩
  · intro bit
    let j : Fin (2 * W) := bit.castLE (Nat.le_mul_of_pos_left _ (by decide))
    change (C.carryAlong (2 * W)).contents (C.carryInputs args hold) C.depth (C.width + j.val) = _
    rw [C.carryAlong_retained args hold le_rfl j]
    exact (show (samplingTestHold q parameter coord bit.val).eval read = _ from by
      rw [samplingTestHold, ite_eq_left bit.isLt]; exact hp bit)
  · intro bit
    let j : Fin (2 * W) := ⟨W + bit.val, by have hb := bit.isLt; change bit.val < W at hb; omega⟩
    change (C.carryAlong (2 * W)).contents (C.carryInputs args hold) C.depth (C.width + j.val) = _
    rw [C.carryAlong_retained args hold le_rfl j]
    change (samplingTestHold q parameter coord (W + bit.val)).eval read = _
    have h : ¬ W + bit.val < 2 ^ q * 2 ^ q := by change ¬ W + bit.val < W; omega
    rw [samplingTestHold, ite_eq_right h, show W + bit.val - 2 ^ q * 2 ^ q = bit.val from
      Nat.add_sub_cancel_left W bit.val]
    exact hc 0 bit

/-- The derivative stage reads the entire parameter prefix and keeps every designated carried
bit. -/
theorem samplingTestDerivativeFrame_reads {frame : LayerSchedule} {q count base carried : ℕ}
    (input : Fin frame.literalCount → Bool) (parameter : Fin (2 ^ q * 2 ^ q) → Bool)
    (hp : ∀ bit : Fin (2 ^ q * 2 ^ q), frame.contents input frame.depth (carried + bit.val)
      = parameter bit) :
    let D := chartHasseNumeratorSchedule q count base 1
    let F := samplingTestDerivativeFrame frame q count base carried
    (∀ bit : Fin (2 ^ q * 2 ^ q), F.contents input F.depth bit.val = D.contents parameter
      D.depth bit.val) ∧
    (∀ i : Fin (carried + 2 * (2 ^ q * 2 ^ q)), F.contents input F.depth (D.width + i.val) =
      frame.contents input frame.depth i.val) := by
  intro D F
  let extra := carried + 2 * (2 ^ q * 2 ^ q)
  let read := frame.contents input frame.depth
  let stay (w : Fin extra) := read w.val
  have hLoad : (fun w : Fin D.literalCount => (AddressedGate.copy (carried + w.val)).eval read) =
      parameter := by
    funext bit
    exact hp bit
  have hFrame : F.contents input F.depth =
      (D.carryAlong extra).contents (D.carryInputs parameter stay) D.depth := by
    change (frame.routeInto (D.carryAlong extra) (D.carryRoute
      (fun w => .copy (carried + w)) AddressedGate.copy)).contents input F.depth = _
    rw [LayerSchedule.routeCarryAlong_contents, hLoad]
    simp only [AddressedGate.eval, stay, read]
  rw [hFrame]
  exact ⟨fun bit => D.carryAlong_core parameter stay (bit.isLt.trans_le D.resultCount_le),
    D.carryAlong_retained parameter stay le_rfl⟩

/-- Gathering one output word chooses exactly its component's source address. -/
theorem samplingTestGather_contents (source : LayerSchedule) {q c d rows : ℕ}
    (input : Fin source.literalCount → Bool) (row : Fin (rows + 3)) (bit : Fin (2 ^ q * 2 ^ q)) :
    let F := source.routeInto (bitSource ((rows + 3) * (2 ^ q * 2 ^ q))) (samplingTestGather q c d)
    F.contents input F.depth (row.val * (2 ^ q * 2 ^ q) + bit.val) =
      source.contents input source.depth
        (if row.val = 0 then d + (c + bit.val)
        else if row.val = 1 then bit.val
        else if row.val = 2 then d + (c + (2 ^ q * 2 ^ q + bit.val))
        else d + ((row.val - 3) * (densePolynomialSumBank q q).width + bit.val)) := by
  intro F
  let w : Fin ((rows + 3) * (2 ^ q * 2 ^ q)) := ⟨_, block_address_lt row bit⟩
  change (source.routeInto (bitSource ((rows + 3) * (2 ^ q * 2 ^ q)))
    (samplingTestGather q c d)).contents input F.depth w.val = _
  rw [LayerSchedule.routeInto_contents, bitSource_contents _ w]
  change (samplingTestGather q c d (row.val * (2 ^ q * 2 ^ q) + bit.val)).eval _ = _
  simp only [samplingTestGather, block_address_div row bit, block_address_mod row bit]
  split_ifs <;> rfl

end RelativizedClasses
