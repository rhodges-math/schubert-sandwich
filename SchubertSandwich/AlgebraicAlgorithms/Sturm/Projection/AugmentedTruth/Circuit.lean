import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.AugmentedTruth.CircuitCore

/-! # Feed the quantifier circuit from a packed chart source -/

namespace RelativizedClasses

/-- The raw row layout has separate fixed-stride profiles and contiguous inherited truth bits. -/
def chartTruthFoldInputRoute (q slots rows stride denominator truths : ℕ)
    (universal : Bool) (wire : ℕ) : AddressedGate :=
  let width := 2 ^ q
  let row := wire % width
  let bank := wire / width
  let start := rows + row * stride
  if row < slots then
    if bank = 0 then .copy start
    else if bank = 1 then .neg (start + denominator)
    else if bank = 2 then
      if universal then .neg (truths + row) else .copy (truths + row)
    else .constant false
  else .constant false

/-- A row produces a witness or counterexample only when it is active and usable. -/
def chartTruthFoldSlotFlag (read : ℕ → Bool) (rows stride denominator truths : ℕ)
    (universal : Bool) (row : ℕ) : Bool :=
  let start := rows + row * stride
  (read start && !read (start + denominator)) &&
    (if universal then !read (truths + row) else read (truths + row))

/-- The input routing produces the intended slot flag within the row count and false on padding. -/
theorem chartTruthFoldFlag_route {q slots rows stride denominator truths : ℕ}
    (read : ℕ → Bool) (universal : Bool) (row : Fin (2 ^ q)) :
    chartTruthFoldFlag
        (fun wire => (chartTruthFoldInputRoute q slots rows stride denominator truths universal
          wire.val).eval read)
        row = if row.val < slots then chartTruthFoldSlotFlag read rows stride denominator truths
          universal row.val
        else false := by
  let start := rows + row.val * stride
  have hBank (bank : Fin 3) :
      (chartTruthFoldInputRoute q slots rows stride denominator truths universal
        (bank.val * (2 ^ q) + row.val)).eval read =
      if row.val < slots then
        if bank.val = 0 then read start
        else if bank.val = 1 then !read (start + denominator)
        else if bank.val = 2 then (if universal then !read (truths + row.val) else read
          (truths + row.val))
        else false
      else false := by
    simp only [chartTruthFoldInputRoute, block_address_mod bank row, block_address_div bank row,
      start]
    by_cases h : row.val < slots
    · rw [ite_eq_left h, ite_eq_left h]
      fin_cases bank <;> cases universal <;> rfl
    · rw [ite_eq_right h, ite_eq_right h, AddressedGate.eval]
  have h₀ : (chartTruthFoldInputRoute q slots rows stride denominator truths universal
    row.val).eval read =
      if row.val < slots then read start else false := by
    simpa using hBank (0 : Fin 3)
  have h₁ : (chartTruthFoldInputRoute q slots rows stride denominator truths universal (2 ^ q +
    row.val)).eval read =
      if row.val < slots then !read (start + denominator) else false := by
    simpa using hBank (1 : Fin 3)
  have h₂ : (chartTruthFoldInputRoute q slots rows stride denominator truths universal (2 * 2 ^ q +
    row.val)).eval read =
      if row.val < slots then (if universal then !read (truths + row.val) else read
        (truths + row.val))
      else false := hBank (2 : Fin 3)
  change (((chartTruthFoldInputRoute q slots rows stride denominator truths universal
    row.val).eval read &&
      (chartTruthFoldInputRoute q slots rows stride denominator truths universal (2 ^ q +
        row.val)).eval read) &&
        (chartTruthFoldInputRoute q slots rows stride denominator truths universal (2 * 2 ^ q +
          row.val)).eval read) = _
  rw [h₀, h₁, h₂]
  by_cases hr : row.val < slots
  · simp [hr, chartTruthFoldSlotFlag, start]
  · simp [hr]

/-- The source remains available after the single Boolean result. -/
abbrev chartTruthFoldCircuit (source : LayerSchedule) (q slots rows stride denominator truths : ℕ)
    (universal : Bool) : LayerSchedule :=
  let W := chartTruthFoldWorker q universal
  source.routeInto (W.carryAlong source.width)
    (W.carryRoute (chartTruthFoldInputRoute q slots rows stride denominator truths universal)
      AddressedGate.copy)

/-- The chart truth fold adds exactly `q + 5` layers to the source. -/
theorem chartTruthFoldCircuit_depth (source : LayerSchedule) (q slots rows stride denominator
    truths : ℕ)
    (universal : Bool) :
    (chartTruthFoldCircuit source q slots rows stride denominator truths universal).depth =
      source.depth + q + 5 := by
  change source.depth + (1 + (chartTruthFoldWorker q universal).depth) = _
  rw [chartTruthFoldWorker_depth]
  omega

/-- The circuit returns the existential or universal truth fold over the specified chart slots. -/
theorem chartTruthFoldCircuit_at (source : LayerSchedule) {q slots : ℕ}
    (hSlots : slots ≤ 2 ^ q) (rows stride denominator truths : ℕ)
    (universal : Bool) (input : Fin source.literalCount → Bool) :
    let C := chartTruthFoldCircuit source q slots rows stride denominator truths universal
    let read := source.contents input source.depth
    let existsFlag := decide (∃ row : Fin slots,
      chartTruthFoldSlotFlag read rows stride denominator truths universal row.val = true)
    C.contents input C.depth 0 = if universal then !existsFlag else existsFlag := by
  intro C read existsFlag
  let W := chartTruthFoldWorker q universal
  let R := chartTruthFoldInputRoute q slots rows stride denominator truths universal
  let args := fun i : Fin (3 * 2 ^ q) => (R i.val).eval read
  change (source.routeInto (W.carryAlong source.width) (W.carryRoute R AddressedGate.copy)).contents
    input _ 0 = _
  rw [LayerSchedule.routeCarryAlong_contents]
  rw [W.carryAlong_core _ _ (show 0 < W.width from by
    rw [chartTruthFoldWorker_width]
    exact Nat.mul_pos (by decide) (Nat.two_pow_pos q))]
  change W.contents args W.depth 0 = _
  rw [chartTruthFoldWorker_at]
  have he : decide (∃ row, chartTruthFoldFlag args row = true) = existsFlag := by
    apply Bool.eq_iff_iff.mpr
    change decide (∃ row, chartTruthFoldFlag args row = true) = true ↔
      decide (∃ row : Fin slots, chartTruthFoldSlotFlag read rows stride denominator truths
        universal row.val = true) = true
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨row, hr⟩
      change chartTruthFoldFlag (fun j => (chartTruthFoldInputRoute q slots rows stride denominator
        truths universal j.val).eval read)
        row = true at hr
      rw [chartTruthFoldFlag_route] at hr
      by_cases h : row.val < slots
      · exact ⟨⟨row.val, h⟩, by simpa only [ite_eq_left h] using hr⟩
      · rw [ite_eq_right h] at hr
        contradiction
    · rintro ⟨row, hr⟩
      refine ⟨row.castLE hSlots, ?_⟩
      change chartTruthFoldFlag (fun j => (chartTruthFoldInputRoute q slots rows stride denominator
        truths universal j.val).eval read)
        (row.castLE hSlots) = true
      rw [chartTruthFoldFlag_route]
      change (if row.val < slots then chartTruthFoldSlotFlag read rows stride denominator truths
        universal row.val
        else false) = true
      rw [ite_eq_left row.isLt]
      exact hr
  rw [he]

end RelativizedClasses
