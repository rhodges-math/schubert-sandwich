import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.TestBank.ThomLayout
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ScheduleFamilyInputAt

/-! # Exact ordinary derivative prefixes appended to the sampling output -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial

private theorem samplingThomWorker_width (q count base order : ℕ) :
    (chartHasseNumeratorSchedule q count base order).width =
      (chartHasseNumeratorSchedule q count base 0).width := by
  let N := 2 ^ q
  let W := N * N
  let width := max (max (max W (W * (wordProductBank q q).width)) (N * (wordSumSchedule q).width)) W
  change width = width
  rfl

private theorem samplingThomWorker_depth (q count base order : ℕ) :
    (chartHasseNumeratorSchedule q count base order).depth =
      (chartHasseNumeratorSchedule q count base 0).depth :=
  (chartHasseNumeratorSchedule_depth q count base order).trans
    (chartHasseNumeratorSchedule_depth q count base 0).symm

private theorem samplingThomLoad_pack_core {q width depth orders parameterStart : ℕ}
    (worker : ℕ → LayerSchedule) (hWidth : ∀ j : Fin orders, (worker j.val).width = width)
    (hDepth : ∀ j : Fin orders, (worker j.val).depth = depth)
    (read : ℕ → Bool) (p : Fin (2 ^ q * 2 ^ q) → Bool)
    (args : ∀ j : Fin orders, Fin (worker j.val).literalCount → Bool)
    (hArgs : ∀ (j : Fin orders) (bit : ℕ), (worker j.val).contents (args j) 0 bit =
      if h : bit < 2 ^ q * 2 ^ q then p ⟨bit, h⟩ else false)
    (hP : ∀ bit : Fin (2 ^ q * 2 ^ q), read (parameterStart + bit.val) = p bit) :
    (fun wire : Fin (orders * width) => (samplingThomLoad q width parameterStart wire.val).eval
      read) =
      parallelScheduleInputs (width := width) args := by
  funext wire
  obtain ⟨row, bit, h⟩ := exists_block_address wire
  rw [show wire = ⟨row.val * width + bit.val, block_address_lt row bit⟩ from Fin.ext h,
    parallelScheduleInputs_at hWidth hDepth args row bit, samplingThomLoad, block_address_mod
      row bit,
    hArgs]
  by_cases hBit : bit.val < 2 ^ q * 2 ^ q
  · rw [ite_eq_left hBit, AddressedGate.eval, dite_eq_left hBit]
    exact hP ⟨bit.val, hBit⟩
  · rw [ite_eq_right hBit, AddressedGate.eval, dite_eq_right hBit]

private theorem samplingThomLoad_pack {q count base orders parameterStart : ℕ}
    (read : ℕ → Bool) (p : Fin (2 ^ q * 2 ^ q) → Bool)
    (hP : ∀ bit : Fin (2 ^ q * 2 ^ q), read (parameterStart + bit.val) = p bit) :
    let worker := chartHasseNumeratorSchedule q count base
    let family := samplingThomFamily q count base orders
    (fun wire : Fin family.literalCount => (samplingThomLoad q (worker 0).width parameterStart
      wire.val).eval
      read) = parallelScheduleInputs (family := worker) (fun _ : Fin orders => p) := by
  intro worker family
  refine samplingThomLoad_pack_core (q := q) (width := (worker 0).width) (depth := (worker 0).depth)
    (orders := orders) (parameterStart := parameterStart) worker
    (fun j => samplingThomWorker_width q count base j.val)
    (fun j => samplingThomWorker_depth q count base j.val) read p (fun _ => p) ?_ hP
  intro row bit
  rfl

/-- A new derivative block reads the same parameter while all preserved bits stay exact. -/
theorem samplingThomBank_contents {source : LayerSchedule} {q count base orders retained
    parameterStart : ℕ}
    (input : Fin source.literalCount → Bool) (p : Fin (2 ^ q * 2 ^ q) → Bool)
    (hP : ∀ bit : Fin (2 ^ q * 2 ^ q), source.contents input source.depth (parameterStart +
      bit.val) = p bit) :
    let W := 2 ^ q * 2 ^ q
    let S := samplingThomBank source q count base orders retained parameterStart
    (∀ i : Fin retained, S.contents input S.depth i.val = source.contents input source.depth
      i.val) ∧
    (∀ (order : Fin orders) (bit : Fin W),
      let D := chartHasseNumeratorSchedule q count base order.val
      S.contents input S.depth (retained + (order.val * W + bit.val)) = D.contents p D.depth
        bit.val) := by
  intro W S
  let worker := chartHasseNumeratorSchedule q count base
  let L := (worker 0).width
  let F := samplingThomFamily q count base orders
  let load := samplingThomLoad q L parameterStart
  let gather := samplingThomGather q L F.width retained
  let frame := source.routeInto (F.carryAlong retained) (F.carryRoute load AddressedGate.copy)
  let out := bitSource (retained + orders * W)
  let args (j : Fin orders) : Fin (worker j.val).literalCount → Bool := p
  let inputs := parallelScheduleInputs (family := worker) (width := L) args
  let keep (i : Fin retained) := source.contents input source.depth i.val
  have hFrame : frame.contents input frame.depth =
      (F.carryAlong retained).contents (F.carryInputs inputs keep) F.depth := by
    change (source.routeInto (F.carryAlong retained) (F.carryRoute load
      AddressedGate.copy)).contents
      input frame.depth = _
    rw [LayerSchedule.routeCarryAlong_contents, samplingThomLoad_pack (q := q) (count := count)
      (base := base) (orders := orders) (parameterStart := parameterStart) _ p hP]
    simp only [keep, AddressedGate.eval, inputs, args]
  constructor
  · intro i
    let pos : Fin (retained + orders * W) := i.castLE (Nat.le_add_right _ _)
    change (frame.routeInto out gather).contents input S.depth pos.val = _
    rw [LayerSchedule.routeInto_contents, bitSource_contents _ pos]
    change (samplingThomGather q L F.width retained i.val).eval (frame.contents input
      frame.depth) = _
    rw [samplingThomGather, ite_eq_left i.isLt, AddressedGate.eval, hFrame,
      F.carryAlong_retained inputs keep le_rfl i]
  · intro order bit D
    let pos : Fin (retained + orders * W) :=
      ⟨retained + (order.val * W + bit.val), Nat.add_lt_add_left (block_address_lt order bit) _⟩
    change (frame.routeInto out gather).contents input S.depth pos.val = _
    rw [LayerSchedule.routeInto_contents, bitSource_contents _ pos]
    change (samplingThomGather q L F.width retained (retained + (order.val * W + bit.val))).eval
      (frame.contents input frame.depth) = _
    have hLater : ¬ retained + (order.val * W + bit.val) < retained := by omega
    rw [samplingThomGather, ite_eq_right hLater, Nat.add_sub_cancel_left, AddressedGate.eval,
      hFrame]
    rw [show (order.val * W + bit.val) / (2 ^ q * 2 ^ q) = order.val from block_address_div
      order bit,
      show (order.val * W + bit.val) % (2 ^ q * 2 ^ q) = bit.val from block_address_mod order bit]
    let j := bit.castLE (worker 0).resultCount_le
    change (F.carryAlong retained).contents (F.carryInputs inputs keep) F.depth (order.val
      * L + j.val) = _
    rw [F.carryAlong_core inputs keep (block_address_lt order j)]
    exact parallelScheduleFamily_contents (family := worker) (width := L) (depth := F.depth)
      (fun i => samplingThomWorker_width q count base i.val)
      (fun i => samplingThomWorker_depth q count base i.val) args F.depth order j

/-- Orders zero through the chosen cap occupy a contiguous suffix of the original bank. -/
theorem samplingThomBank_prefix {source : LayerSchedule} {q b base orders retained
    parameterStart : ℕ}
    (hb : 1 < base) (p : Polynomial (MvPolynomial (Fin b) ℤ))
    (hp : (flattenUnivariate b p).totalDegree < base) (hCount : base ^ (b + 1) ≤ 2 ^ q)
    (hOrders : orders ≤ 2 ^ q) (input : Fin source.literalCount → Bool)
    (hRead : ∀ bit : Fin (2 ^ q * 2 ^ q), source.contents input source.depth (parameterStart
      + bit.val) =
      polynomialPrefixBits (radixWordPolynomial (q := q) base (flattenUnivariate b p)) bit) :
    let W := 2 ^ q * 2 ^ q
    let S := samplingThomBank source q (base ^ (b + 1)) base orders retained parameterStart
    (∀ i : Fin retained, S.contents input S.depth i.val = source.contents input source.depth
      i.val) ∧
    (∀ (order : Fin orders) (bit : Fin W), S.contents input S.depth (retained + (order.val *
      W + bit.val)) =
      polynomialPrefixBits (radixWordPolynomial (q := q) base
        (flattenUnivariate b ((Polynomial.derivative^[order.val]) p))) bit) := by
  obtain ⟨hKeep, hD⟩ := samplingThomBank_contents (count := base ^ (b + 1)) (base := base)
    (orders := orders) (retained := retained) input _ hRead
  exact ⟨hKeep, fun order bit => (hD order bit).trans
    (samplingThomDerivative_prefix hb p hp hCount (order.isLt.trans_le hOrders) bit)⟩

end RelativizedClasses
