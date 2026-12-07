import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Factor.Interface
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Moment.SplitSchedule
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Newton.Rounding
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction.Dims
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Moment.NumeratorSchedule
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Moment.Numerator

/-! # Factors layer: the schedule

`factorSchedule q d k r c m side` reads the node record followed by the selection word and
computes one side's child record:

1. `factorMomentBank`: for each `moment ≤ k` an arm builds the packet
   `(X^moment * rec', rec, center, slope)` (the slope record `(2·band+1) / (2d(2d+1))` is wired
   from the band word) and runs `fractionSplitMomentSchedule` with the budget's own counts;
2. `factorNewtonBank`: the `k` Newton arms `newtonRoundedCoefficientSchedule q k j width prec`;
3. the assembly route writes the rounded coefficients, the leading `2^prec` and the
   denominator `2^prec` in `scaledPolynomialRecordBits` order.

All banks are parallel (`broadcastFamily`); the depth is polynomial in `q`. -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- The node budget at degree `d` with radius, clearance and matching exponents `r c m`. -/
def factorBudget (d r c m : ℕ) : NeffPanelBudget := ⟨d, c, r, m⟩

/-- Taylor-term bank height. -/
def factorTermDepth (d r c m : ℕ) : ℕ := ((factorBudget d r c m).taylorOrder + 1).size

/-- Panel bank height on each ray. -/
def factorPanelDepth (d r c m : ℕ) : ℕ := ((factorBudget d r c m).samples + 1).size

/-- Machin bank height. -/
def factorPiDepth (d r c m : ℕ) : ℕ := ((factorBudget d r c m).piPrecision + 2).size

/-- The fixed-scale width of the Newton divisions: `2^(q/2-2)`. -/
def factorDivisionWidth (q : ℕ) : ℕ := 2 ^ (q / 2 - 2)

/-- Offset of the band word in the factor input. -/
def factorBandBase (q : ℕ) : ℕ := scaledPolynomialRecordWidth q + 1 + 3 * 2 ^ q

/-- The slope record `(2·band+1, 0, 2d(2d+1))`, read from the band word. -/
def factorSlopeGate (q d wire : ℕ) : AddressedGate :=
  if wire < 2 ^ q then
    (if wire = 0 then .constant true else .copy (factorBandBase q + (wire - 1)))
  else if wire < 2 * 2 ^ q then .constant false
  else .constant ((2 * d * (2 * d + 1)).testBit (wire - 2 * 2 ^ q))

/-- Node record, center record and slope record, in `splitMomentInputs` order. -/
def factorRestRoute (q d wire : ℕ) : AddressedGate :=
  if wire < scaledPolynomialRecordWidth q then .copy wire
  else if wire < scaledPolynomialRecordWidth q + 3 * 2 ^ q then
    .copy (scaledPolynomialRecordWidth q + 1 + (wire - scaledPolynomialRecordWidth q))
  else factorSlopeGate q d (wire - (scaledPolynomialRecordWidth q + 3 * 2 ^ q))

/-- The moment numerator arm. -/
abbrev factorNumeratorArm (q moment : ℕ) : LayerSchedule :=
  (bitSource (scaledPolynomialRecordWidth q + neffSelectionWidth q)).routeInto
    (momentNumeratorSchedule q moment) AddressedGate.copy

/-- The node record, center and slope arm. -/
abbrev factorRestArm (q d : ℕ) : LayerSchedule :=
  (bitSource (scaledPolynomialRecordWidth q + neffSelectionWidth q)).routeInto
    (bitSource (scaledPolynomialRecordWidth q + 2 * (3 * 2 ^ q))) (factorRestRoute q d)

/-- The packet of one moment. -/
abbrev factorMomentFrame (q d moment : ℕ) : LayerSchedule :=
  (factorNumeratorArm q moment).parallelPair (factorRestArm q d)

/-- The contour moment schedule with the budget's own counts. -/
noncomputable abbrev factorContourMoment (q d r c m : ℕ) (side : Bool) : LayerSchedule :=
  let B := factorBudget d r c m
  fractionSplitMomentSchedule q (factorTermDepth d r c m) (2 * d) d B.taylorOrder
    (factorPanelDepth d r c m) B.denominator B.startBits B.samples (factorPiDepth d r c m)
    B.piPrecision side

/-- One moment arm. -/
noncomputable abbrev factorMomentArm (q d r c m : ℕ) (side : Bool) (moment : ℕ) : LayerSchedule :=
  (factorMomentFrame q d moment).routeInto (factorContourMoment q d r c m side) AddressedGate.copy

/-- All moments `0, …, k`. -/
noncomputable abbrev factorMomentBank (q d k r c m : ℕ) (side : Bool) : LayerSchedule :=
  broadcastFamily (factorMomentArm q d r c m side) (k + 1)

/-- Gather the moment records into consecutive record slots. -/
def factorMomentGather (q armWidth wire : ℕ) : AddressedGate :=
  .copy (wire / (3 * 2 ^ q) * armWidth + wire % (3 * 2 ^ q))

/-- The common width of the moment arms. -/
noncomputable def factorMomentArmWidth (q d r c m : ℕ) (side : Bool) : ℕ :=
  (factorMomentArm q d r c m side 0).width

/-- The Newton coefficient arms `j < k`. -/
abbrev factorNewtonBank (q k prec : ℕ) : LayerSchedule :=
  broadcastFamily (fun j => newtonRoundedCoefficientSchedule q k j (factorDivisionWidth q) prec) k

/-- The common width of the Newton arms. -/
def factorNewtonArmWidth (q k prec : ℕ) : ℕ :=
  (newtonRoundedCoefficientSchedule q k 0 (factorDivisionWidth q) prec).width

/-- Write the child record: rounded coefficients below `k`, leading `2^prec`, denominator
`2^prec`. -/
def factorAssembly (q k prec newtonWidth wire : ℕ) : AddressedGate :=
  if wire < 2 ^ q * 2 ^ q then
    let j := wire / 2 ^ q
    let bit := wire % 2 ^ q
    if j < k then .copy (j * newtonWidth + bit)
    else if j = k then .constant (decide (bit = prec)) else .constant false
  else if wire < 2 * (2 ^ q * 2 ^ q) then .constant false
  else .constant (decide (wire - 2 * (2 ^ q * 2 ^ q) = prec))

/-- The Factors schedule for one side. -/
noncomputable abbrev factorSchedule (q d k r c m : ℕ) (side : Bool) : LayerSchedule :=
  ((factorMomentBank q d k r c m side).routeInto (factorNewtonBank q k (factorBudget d r c
    m).roundPrecision)
      (factorMomentGather q (factorMomentArmWidth q d r c m side))).routeInto
    (bitSource (scaledPolynomialRecordWidth q))
    (factorAssembly q k (factorBudget d r c m).roundPrecision
      (factorNewtonArmWidth q k (factorBudget d r c m).roundPrecision))

/-! ## Dimensions -/

open LayerSchedule in
/-- All moment arms for the same shape and side have identical dimensions. -/
theorem factorMomentArm_dims (q d r c m : ℕ) (side : Bool) (j j' : ℕ) :
    (factorMomentArm q d r c m side j).dims = (factorMomentArm q d r c m side j').dims :=
  dims_routeInto (dims_parallelPair (dims_routeInto rfl (dims_routeInto rfl rfl)) rfl) rfl

open LayerSchedule in
/-- Equal representative dimensions give equal dimensions after parallel broadcast. -/
theorem dims_broadcastFamily {f g : ℕ → LayerSchedule} (h : (f 0).dims = (g 0).dims) (n : ℕ) :
    (broadcastFamily f n).dims = (broadcastFamily g n).dims := by
  have hl := literalCount_eq_of_dims h
  have hw := width_eq_of_dims h
  have hd := depth_eq_of_dims h
  refine dims_routeInto ?_ ?_
  · show (bitSource (f 0).literalCount).dims = (bitSource (g 0).literalCount).dims
    rw [hl]
  · show (n * (f 0).width, (f 0).depth, n * (f 0).width, n * (f 0).width) =
      (n * (g 0).width, (g 0).depth, n * (g 0).width, n * (g 0).width)
    rw [hw, hd]

open LayerSchedule in
/-- The rounded Newton circuit has dimensions independent of the coefficient index. -/
theorem newtonRoundedCoefficientSchedule_dims (q k j j' width prec : ℕ) :
    (newtonRoundedCoefficientSchedule q k j width prec).dims =
      (newtonRoundedCoefficientSchedule q k j' width prec).dims :=
  dims_routeInto (dims_routeInto (dims_broadcastFamily (dims_routeInto rfl rfl) 2) rfl) rfl

end RelativizedClasses
