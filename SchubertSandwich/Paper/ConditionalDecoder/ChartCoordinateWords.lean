import SchubertSandwich.Paper.ConditionalDecoder.ChartFreeOrder
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.BinaryAddressDivision

/-! # Numeric positions in a chart with an optional skipped radial coordinate -/

namespace Sandwich

open Complexity RelativizedClasses

/-- Recover the source coordinate of a free position, skipping a fixed face coordinate. -/
def chartSourceIndex (face : Option ℕ) (free : ℕ) : ℕ :=
  match face with
  | none => free
  | some fixed => if free < fixed then free else free + 1

/-- The packed source index agrees with the chart's canonical free-coordinate order. -/
theorem chartSourceIndex_spec {n : ℕ} (c : TargetChart n) (i : Fin c.freeCount) :
    chartSourceIndex (c.face.map (fun x => x.1.val.val)) i.val = (c.freeOrder.symm i).val.val := by
  cases c with
  | mk negative face =>
    cases face with
    | none => rfl
    | some face =>
      let p := face.1.val
      have hd : 2 * (n * n) - 1 + 1 = 2 * (n * n) := by have h := p.isLt; omega
      let e : Fin (2 * (n * n)) ≃ Fin (2 * (n * n) - 1 + 1) := finCongr hd.symm
      let ep := e p
      change Fin (2 * (n * n) - 1) at i
      change (if i.val < p.val then i.val else i.val + 1) = (ep.succAbove i).val
      by_cases h : i.val < p.val
      · have hi : i.castSucc < ep := h
        rw [ite_eq_left h, Fin.succAbove_of_castSucc_lt _ _ hi]
        rfl
      · have hi : ep ≤ i.castSucc := Nat.le_of_not_gt h
        rw [ite_eq_right h, Fin.succAbove_of_le_castSucc _ _ hi]
        rfl

/-- Map a nonfixed original index back into the free coordinates. -/
def chartFreeIndex (face : Option ℕ) (source : ℕ) : ℕ :=
  match face with
  | none => source
  | some fixed => if source ≤ fixed then source else source - 1

/-- The free index is the inverse of the chart source index on every available coordinate. -/
theorem chartFreeIndex_spec {n : ℕ} (c : TargetChart n) (i : c.Free) :
    chartFreeIndex (c.face.map (fun x => x.1.val.val)) i.val.val = (c.freeOrder i).val := by
  have h := chartSourceIndex_spec c (c.freeOrder i)
  rw [Equiv.symm_apply_apply] at h
  rw [← h]
  rcases c.face with _ | fixed
  · rfl
  · unfold chartSourceIndex chartFreeIndex
    cases hside : decide ((c.freeOrder i).val < fixed.1.val.val)
    · have hle := Nat.le_of_not_gt (of_decide_eq_false hside)
      simp only [Option.map_some, ite_eq_right (of_decide_eq_false hside)]
      rw [ite_eq_right (by omega), Nat.add_sub_cancel]
    · have hl := of_decide_eq_true hside
      simp only [Option.map_some, ite_eq_left hl, ite_eq_left hl.le]

/-- The forward coordinate translation uses one binary comparison and addition. -/
theorem chartSourceIndex_bits_mem_FP {I J : List Bool → List Bool}
    (hi : I ∈ FP) (hj : J ∈ FP) {hasFace : List Bool → Prop} [DecidablePred hasFace]
    (hf : FPPred hasFace) :
    (fun x => (chartSourceIndex (if hasFace x then some (Nat.fromBitsLE (J x)) else none)
      (Nat.fromBitsLE (I x))).bits) ∈ FP := by
  have norm : (fun x => (Nat.fromBitsLE (I x)).bits) ∈ FP :=
    mem_FP_of_eq (binaryAddressAdd_mem_FP hi (constFn_mem_FP [])) fun x =>
      congrArg Nat.bits (Nat.add_zero (Nat.fromBitsLE (I x)))
  have plus := binaryAddressAdd_mem_FP hi (constFn_mem_FP [true])
  refine mem_FP_of_eq (FPPred.ite_mem_FP
    (hf.and (binaryAddressLt_fpPred hi hj).not) plus norm) fun x => ?_
  by_cases h : hasFace x
  · by_cases hcmp : Nat.fromBitsLE (I x) < Nat.fromBitsLE (J x)
    · simp [h, chartSourceIndex, hcmp]
    · simp [h, chartSourceIndex, hcmp]
      rfl
  · simp [h, chartSourceIndex]

/-- The inverse coordinate translation uses one binary comparison and saturated subtraction. -/
theorem chartFreeIndex_bits_mem_FP {I J : List Bool → List Bool}
    (hi : I ∈ FP) (hj : J ∈ FP) {hasFace : List Bool → Prop} [DecidablePred hasFace]
    (hf : FPPred hasFace) :
    (fun x => (chartFreeIndex (if hasFace x then some (Nat.fromBitsLE (J x)) else none)
      (Nat.fromBitsLE (I x))).bits) ∈ FP := by
  have norm : (fun x => (Nat.fromBitsLE (I x)).bits) ∈ FP :=
    mem_FP_of_eq (binaryAddressAdd_mem_FP hi (constFn_mem_FP [])) fun x =>
      congrArg Nat.bits (Nat.add_zero (Nat.fromBitsLE (I x)))
  have minus := binaryAddressSub_mem_FP hi (constFn_mem_FP [true])
  refine mem_FP_of_eq (FPPred.ite_mem_FP
    (hf.and (binaryAddressLt_fpPred hj hi)) minus norm) fun x => ?_
  by_cases h : hasFace x
  · by_cases hcmp : Nat.fromBitsLE (J x) < Nat.fromBitsLE (I x)
    · simp [h, chartFreeIndex, hcmp, Nat.not_le.mpr hcmp]
      rfl
    · simp [h, chartFreeIndex, hcmp, Nat.le_of_not_gt hcmp]
  · simp [h, chartFreeIndex]

end Sandwich
