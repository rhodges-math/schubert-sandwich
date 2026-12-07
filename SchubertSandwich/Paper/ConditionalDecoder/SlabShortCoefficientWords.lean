import SchubertSandwich.Paper.ConditionalDecoder.SlabOrderedPowers
import SchubertSandwich.Paper.ConditionalDecoder.ShiftedCoefficientWord

/-! # Bit words for the sparse coefficients with fixed small mantissas -/

namespace Sandwich

open Complexity RelativizedClasses PolynomialSystems

/-- A fixed mantissa is written alongside a shift given in binary. -/
def smallShiftWord (mantissa : ℤ) (shift : ℕ) : List Bool :=
  ({ mantissa := mantissa, shift := shift } : ShiftedCoefficient).code

/-- The numerical size of the shift does not affect the cost of the writer. -/
theorem smallShiftWord_mem_FP (m : ℤ) {S : List Bool → List Bool} (hs : S ∈ FP) :
    (fun x => smallShiftWord m (Nat.fromBitsLE (S x))) ∈ FP := by
  have hs' := mem_FP_of_eq (binaryAddressAdd_mem_FP hs (constFn_mem_FP [])) fun _ => rfl
  exact Cobham.appendFn_mem_FP (constFn_mem_FP [decide (m < 0)])
    (mem_FP_pair (constFn_mem_FP m.natAbs.bits) hs')

/-- Selecting a sparse term uses equality on short binary monomial addresses. -/
theorem selectSlabTerm_mem_FP {Slot Term A B : List Bool → List Bool}
    (hs : Slot ∈ FP) (ht : Term ∈ FP) (ha : A ∈ FP) (hb : B ∈ FP) :
    (fun x => if Nat.fromBitsLE (Slot x) = Nat.fromBitsLE (Term x) then A x else B x) ∈ FP := by
  have h : FPPred (fun x => Nat.fromBitsLE (Slot x) = Nat.fromBitsLE (Term x)) :=
    ((binaryAddressLt_fpPred hs ht).not.and (binaryAddressLt_fpPred ht hs).not).of_iff
      (fun _ => by omega)
  exact FPPred.ite_mem_FP h ha hb

/-- The maximum equation has exactly the normal variable and its signed unit constant. -/
def slabMaximumWord (slot normal shift : ℕ) (negative : Bool) : List Bool :=
  if slot = 0 then smallShiftWord (if negative then 1 else -1) shift
  else if slot = normal then smallShiftWord 1 shift
  else smallShiftWord 0 shift

/-- Producing the maximum equation's compact coefficient uses three short alternatives. -/
theorem slabMaximumWord_mem_FP {S N F : List Bool → List Bool} (hs : S ∈ FP) (hn : N ∈ FP)
    (hf : F ∈ FP) {negative : List Bool → Prop} [DecidablePred negative] (he : FPPred negative) :
    (fun x => slabMaximumWord (Nat.fromBitsLE (S x)) (Nat.fromBitsLE (N x))
      (Nat.fromBitsLE (F x)) (decide (negative x))) ∈ FP := by
  have hconst := FPPred.ite_mem_FP he (smallShiftWord_mem_FP 1 hf) (smallShiftWord_mem_FP (-1) hf)
  have hn := selectSlabTerm_mem_FP hs hn (smallShiftWord_mem_FP 1 hf) (smallShiftWord_mem_FP 0 hf)
  refine mem_FP_of_eq (selectSlabTerm_mem_FP hs (constFn_mem_FP []) hconst hn) fun x => ?_
  unfold slabMaximumWord
  by_cases h : negative x <;> simp [h, show Nat.fromBitsLE [] = 0 from rfl]

/-- A box inequality has constant 1 or 0 and a signed chart coordinate. -/
def slabBoxWord (slot coordinate shift : ℕ) (upper lowerNegative : Bool) : List Bool :=
  if slot = 0 then smallShiftWord (if upper || lowerNegative then 1 else 0) shift
  else if slot = coordinate then smallShiftWord (if upper then -1 else 1) shift
  else smallShiftWord 0 shift

/-- The box-bound coefficient requires two comparisons and the chart's low-endpoint sign. -/
theorem slabBoxWord_mem_FP {S N F : List Bool → List Bool} (hs : S ∈ FP) (hn : N ∈ FP)
    (hf : F ∈ FP) {upper low : List Bool → Prop} [DecidablePred upper] [DecidablePred low]
    (hu : FPPred upper) (hl : FPPred low) :
    (fun x => slabBoxWord (Nat.fromBitsLE (S x)) (Nat.fromBitsLE (N x)) (Nat.fromBitsLE (F x))
      (decide (upper x)) (decide (low x))) ∈ FP := by
  have hconst := FPPred.ite_mem_FP (hu.or hl) (smallShiftWord_mem_FP 1 hf) (smallShiftWord_mem_FP
    0 hf)
  have hvar := FPPred.ite_mem_FP hu (smallShiftWord_mem_FP (-1) hf) (smallShiftWord_mem_FP 1 hf)
  have hx := selectSlabTerm_mem_FP hs hn hvar (smallShiftWord_mem_FP 0 hf)
  refine mem_FP_of_eq (selectSlabTerm_mem_FP hs (constFn_mem_FP []) hconst hx) fun x => ?_
  by_cases hu' : upper x <;> by_cases hl' : low x <;> simp [slabBoxWord, hu', hl',
    show Nat.fromBitsLE [] = 0 from rfl]

/-- The two off-pivot variable coefficients use the common denominator and the width shift. -/
def slabOffPivotWord (slot output slack fullShift widthShift : ℕ) : List Bool :=
  if slot = slack then smallShiftWord (-3) widthShift
  else if slot = output then smallShiftWord 1 fullShift
  else smallShiftWord 0 fullShift

/-- Only the constant case of an off-pivot equation needs a prior record. -/
theorem slabOffPivotWord_mem_FP {S O V F W : List Bool → List Bool} (hs : S ∈ FP)
    (ho : O ∈ FP) (hv : V ∈ FP) (hf : F ∈ FP) (hw : W ∈ FP) :
    (fun x => slabOffPivotWord (Nat.fromBitsLE (S x)) (Nat.fromBitsLE (O x)) (Nat.fromBitsLE (V x))
      (Nat.fromBitsLE (F x)) (Nat.fromBitsLE (W x))) ∈ FP :=
  selectSlabTerm_mem_FP hs hv (smallShiftWord_mem_FP (-3) hw)
    (selectSlabTerm_mem_FP hs ho (smallShiftWord_mem_FP 1 hf) (smallShiftWord_mem_FP 0 hf))

/-- The free-variable equation uses the pivot output, slack and endpoint wires. -/
def slabEndpointWord (slot output slack endpoint fullShift radiusShift : ℕ) : List Bool :=
  if slot = slack then smallShiftWord 1 radiusShift
  else if slot = output then smallShiftWord 1 fullShift
  else if slot = endpoint then smallShiftWord (-1) fullShift
  else smallShiftWord 0 fullShift

/-- The free-variable equation has three guarded coefficient positions. -/
theorem slabEndpointWord_mem_FP {S O V Y F R : List Bool → List Bool} (hs : S ∈ FP)
    (ho : O ∈ FP) (hv : V ∈ FP) (hy : Y ∈ FP) (hf : F ∈ FP) (hr : R ∈ FP) :
    (fun x => slabEndpointWord (Nat.fromBitsLE (S x)) (Nat.fromBitsLE (O x)) (Nat.fromBitsLE (V x))
      (Nat.fromBitsLE (Y x)) (Nat.fromBitsLE (F x)) (Nat.fromBitsLE (R x))) ∈ FP :=
  selectSlabTerm_mem_FP hs hv (smallShiftWord_mem_FP 1 hr)
    (selectSlabTerm_mem_FP hs ho (smallShiftWord_mem_FP 1 hf)
      (selectSlabTerm_mem_FP hs hy (smallShiftWord_mem_FP (-1) hf) (smallShiftWord_mem_FP 0 hf)))

/-- For a bin inequality, the constant has its own shift and only one quadratic term is possible. -/
def slabBinWord (slot quadratic constShift fullShift : ℕ) (lower emptyLower : Bool) : List Bool :=
  if slot = 0 then
    if lower then if emptyLower then smallShiftWord 0 0 else smallShiftWord (-1) constShift
    else smallShiftWord 1 constShift
  else if slot = quadratic then smallShiftWord (if lower then 1 else -1) fullShift
  else smallShiftWord 0 fullShift

/-- The three bin inequalities use the same compact writer with different shifts and wire
numbers. -/
theorem slabBinWord_mem_FP {S Q C F : List Bool → List Bool} (hs : S ∈ FP)
    (hq : Q ∈ FP) (hc : C ∈ FP) (hf : F ∈ FP) {lower emptyLower : List Bool → Prop}
    [DecidablePred lower] [DecidablePred emptyLower] (hl : FPPred lower) (he : FPPred emptyLower) :
    (fun x => slabBinWord (Nat.fromBitsLE (S x)) (Nat.fromBitsLE (Q x))
      (Nat.fromBitsLE (C x)) (Nat.fromBitsLE (F x)) (decide (lower x)) (decide (emptyLower
        x))) ∈ FP := by
  have hlower := FPPred.ite_mem_FP he (constFn_mem_FP (smallShiftWord 0 0)) (smallShiftWord_mem_FP
    (-1) hc)
  have hconst := FPPred.ite_mem_FP hl hlower (smallShiftWord_mem_FP 1 hc)
  have hquadratic := FPPred.ite_mem_FP hl (smallShiftWord_mem_FP 1 hf) (smallShiftWord_mem_FP
    (-1) hf)
  have hn := selectSlabTerm_mem_FP hs hq hquadratic (smallShiftWord_mem_FP 0 hf)
  refine mem_FP_of_eq (selectSlabTerm_mem_FP hs (constFn_mem_FP []) hconst hn) fun x => ?_
  by_cases hl' : lower x <;> by_cases he' : emptyLower x <;> simp [slabBinWord, hl', he',
    show Nat.fromBitsLE [] = 0 from rfl]

end Sandwich
