import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Factor.Schedule
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Panel.BudgetDirectory
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.BitTests

/-! # Factors layer: compact directory of the schedule

Every stage of `factorSchedule` has a `LayerDirectory` when `q` is unary and `d k r c m` are
compact numbers: the moment arms use `momentNumeratorDirectory` and `fractionSplitMomentDirectory`,
the Newton arms `newtonRoundedCoefficientDirectory`, and the routes are explicit address
arithmetic. -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev cst := DirectoryNat.constant

/-- The numerical factor budget has a directory from the degree and the three precision fields. -/
theorem factorBudgetDirectory {d r c m : List Bool → ℕ} (hd : DirectoryNat d) (hr : DirectoryNat r)
    (hc : DirectoryNat c) (hm : DirectoryNat m) :
    NeffPanelBudgetDirectory (fun x => factorBudget (d x) (r x) (c x) (m x)) :=
  ⟨hd, hc, hr, hm⟩

/-- A unary word exponent gives a binary directory for the polynomial record width. -/
theorem recordWidth_dir {q : List Bool → ℕ} (hq : UnaryFn q) :
    DirectoryNat (fun x => scaledPolynomialRecordWidth (q x)) :=
  (((cst 2).mul ((DirectoryNat.twoPow hq).mul (DirectoryNat.twoPow hq))).add (DirectoryNat.twoPow
    hq)).congr
    fun _ => rfl

/-- A unary word exponent gives a binary directory for the selection record width. -/
theorem selectionWidth_dir {q : List Bool → ℕ} (hq : UnaryFn q) :
    DirectoryNat (fun x => neffSelectionWidth (q x)) :=
  (((cst 1).add ((cst 3).mul (DirectoryNat.twoPow hq))).add ((cst 3).mul (DirectoryNat.twoPow
    hq))).congr
    fun _ => rfl

/-- The band offset in a selection record has a binary directory. -/
theorem bandBase_dir {q : List Bool → ℕ} (hq : UnaryFn q) :
    DirectoryNat (fun x => factorBandBase (q x)) :=
  (((recordWidth_dir hq).add (cst 1)).add ((cst 3).mul (DirectoryNat.twoPow hq))).congr fun _ => rfl

/-- The slope gate is addressable from the word exponent and polynomial degree. -/
theorem factorSlopeGate_dir {q d wire : List Bool → ℕ} (hq : UnaryFn q) (hd : DirectoryNat d)
    (hw : DirectoryNat wire) : DirectoryGate (fun x => factorSlopeGate (q x) (d x) (wire x)) := by
  let n := DirectoryNat.twoPow hq
  let slope := ((cst 2).mul hd).mul (((cst 2).mul hd).add (cst 1))
  unfold factorSlopeGate
  exact .branch (hw.lt n)
    (.branch (hw.eq (cst 0)) (DirectoryGate.constant true) (.copy ((bandBase_dir hq).add
      (hw.sub (cst 1)))))
    (.branch (hw.lt ((cst 2).mul n)) (DirectoryGate.constant false)
      (.literal (DirectoryNat.testBit slope (hw.sub ((cst 2).mul n)))))

/-- The remaining factor stage's input routing has a uniform gate directory. -/
theorem factorRestRoute_dir {q d wire : List Bool → ℕ} (hq : UnaryFn q) (hd : DirectoryNat d)
    (hw : DirectoryNat wire) : DirectoryGate (fun x => factorRestRoute (q x) (d x) (wire x)) := by
  let W := recordWidth_dir hq
  let F := (cst 3).mul (DirectoryNat.twoPow hq)
  unfold factorRestRoute
  exact .branch (hw.lt W) (.copy hw)
    (.branch (hw.lt (W.add F)) (.copy ((W.add (cst 1)).add (hw.sub W)))
      (factorSlopeGate_dir hq hd (hw.sub (W.add F))))

/-- The combined input width is the sum of the polynomial and selection record widths in the
directory. -/
theorem factorInputWidth_dir {q : List Bool → ℕ} (hq : UnaryFn q) :
    DirectoryNat (fun x => scaledPolynomialRecordWidth (q x) + neffSelectionWidth (q x)) :=
  (recordWidth_dir hq).add (selectionWidth_dir hq)

/-- The directory addresses the frame that supplies polynomial and contour operands for one
moment. -/
theorem factorMomentFrame_dir {q d moment : List Bool → ℕ} (hq : UnaryFn q) (hd : DirectoryNat d)
    (hmo : DirectoryNat moment) :
    LayerDirectory (fun x => factorMomentFrame (q x) (d x) (moment x)) := by
  have num : LayerDirectory (fun x => factorNumeratorArm (q x) (moment x)) :=
    (LayerDirectory.source (factorInputWidth_dir hq)).routeInto (momentNumeratorDirectory hq hmo)
      (fun _ _ hw => .copy hw)
  have rest : LayerDirectory (fun x => factorRestArm (q x) (d x)) :=
    (LayerDirectory.source (factorInputWidth_dir hq)).routeInto
      (LayerDirectory.source ((recordWidth_dir hq).add ((cst 2).mul ((cst 3).mul
        (DirectoryNat.twoPow hq)))))
      (fun hs _ hw => factorRestRoute_dir (hq.comp hs) (hd.comp hs) hw)
  exact num.parallelPair rest

/-- The contour moment schedule has a directory for its shape, budget and chosen side. -/
theorem factorContourMoment_dir {q d r c m : List Bool → ℕ} (hq : UnaryFn q) (hd : DirectoryNat d)
    (hr : DirectoryNat r) (hc : DirectoryNat c) (hm : DirectoryNat m) (side : Bool) :
    LayerDirectory (fun x => factorContourMoment (q x) (d x) (r x) (c x) (m x) side) := by
  let B := factorBudgetDirectory hd hr hc hm
  obtain ⟨hn, ht, hpi⟩ := B.bankDepths
  have ht' : UnaryFn (fun x => factorTermDepth (d x) (r x) (c x) (m x)) := ht
  have hn' : UnaryFn (fun x => factorPanelDepth (d x) (r x) (c x) (m x)) := hn
  have hpi' : UnaryFn (fun x => factorPiDepth (d x) (r x) (c x) (m x)) := hpi
  have h2d : DirectoryNat (fun x => 2 * d x) := (cst 2).mul hd
  exact fractionSplitMomentDirectory (q := q) (termDepth := fun x => factorTermDepth (d x)
    (r x) (c x) (m x))
    (pDegree := fun x => 2 * d x) (rDegree := d)
    (order := fun x => (factorBudget (d x) (r x) (c x) (m x)).taylorOrder)
    (panelDepth := fun x => factorPanelDepth (d x) (r x) (c x) (m x))
    (denominator := fun x => (factorBudget (d x) (r x) (c x) (m x)).denominator)
    (precision := fun x => (factorBudget (d x) (r x) (c x) (m x)).startBits)
    (samples := fun x => (factorBudget (d x) (r x) (c x) (m x)).samples)
    (piDepth := fun x => factorPiDepth (d x) (r x) (c x) (m x))
    (piPrecision := fun x => (factorBudget (d x) (r x) (c x) (m x)).piPrecision)
    hq ht' h2d hd B.taylorOrder hn' B.denominator B.startBits B.samples hpi' B.piPrecision side

/-- Each requested moment arm is uniformly addressable from the moment index. -/
theorem factorMomentArm_dir {q d r c m moment : List Bool → ℕ} (hq : UnaryFn q)
    (hd : DirectoryNat d)
    (hr : DirectoryNat r) (hc : DirectoryNat c) (hm : DirectoryNat m) (hmo : DirectoryNat moment)
      (side : Bool) :
    LayerDirectory (fun x => factorMomentArm (q x) (d x) (r x) (c x) (m x) side (moment x)) :=
  (factorMomentFrame_dir hq hd hmo).routeInto (factorContourMoment_dir hq hd hr hc hm side)
    (fun _ _ hw => .copy hw)

/-- The parallel moment bank has a uniform directory from the shape and factor budget. -/
theorem factorMomentBank_dir {q d k r c m : List Bool → ℕ} (hq : UnaryFn q) (hd : DirectoryNat d)
    (hk : DirectoryNat k) (hr : DirectoryNat r) (hc : DirectoryNat c) (hm : DirectoryNat m)
      (side : Bool) :
    LayerDirectory (fun x => factorMomentBank (q x) (d x) (k x) (r x) (c x) (m x) side) := by
  refine broadcastFamilyDirectory (family := fun x => factorMomentArm (q x) (d x) (r x)
    (c x) (m x) side)
    (hk.add (cst 1)) (factorMomentArm_dir hq hd hr hc hm (cst 0) side) ?_
  intro shape block layer wire hs hblk hl hw
  exact (factorMomentArm_dir (hq.comp hs) (hd.comp hs) (hr.comp hs) (hc.comp hs) (hm.comp hs)
    hblk side).router
    id_mem_FP hl hw

/-- The factor division width has a binary directory from the word exponent. -/
theorem factorDivisionWidth_dir {q : List Bool → ℕ} (hq : UnaryFn q) :
    DirectoryNat (fun x => factorDivisionWidth (q x)) :=
  (DirectoryNat.twoPow ((hq.div (UnaryFn.const 2)).sub (UnaryFn.const 2))).congr fun _ => rfl

/-- One rounded Newton coefficient has a uniform directory from its index, precision and degree. -/
theorem factorNewtonArm_dir {q k j prec : List Bool → ℕ} (hq : UnaryFn q) (hk : DirectoryNat k)
    (hj : DirectoryNat j) (hp : DirectoryNat prec) :
    LayerDirectory (fun x => newtonRoundedCoefficientSchedule (q x) (k x) (j x) (factorDivisionWidth
      (q x)) (prec x)) :=
  newtonRoundedCoefficientDirectory hq hk hj (factorDivisionWidth_dir hq) hp

/-- The Newton coefficient bank has a uniform connection directory. -/
theorem factorNewtonBank_dir {q k prec : List Bool → ℕ} (hq : UnaryFn q) (hk : DirectoryNat k)
    (hp : DirectoryNat prec) :
    LayerDirectory (fun x => factorNewtonBank (q x) (k x) (prec x)) := by
  refine broadcastFamilyDirectory
    (family := fun x j => newtonRoundedCoefficientSchedule (q x) (k x) j (factorDivisionWidth
      (q x)) (prec x))
    hk (factorNewtonArm_dir hq hk (cst 0) hp) ?_
  intro shape block layer wire hs hblk hl hw
  exact (factorNewtonArm_dir (hq.comp hs) (hk.comp hs) hblk (hp.comp hs)).router id_mem_FP hl hw

/-- The full factor schedule is log-space uniform in its shape parameters. -/
theorem factorSchedule_dir {q d k r c m : List Bool → ℕ} (side : Bool) (hq : UnaryFn q)
    (hd : DirectoryNat d)
    (hk : DirectoryNat k) (hr : DirectoryNat r) (hc : DirectoryNat c) (hm : DirectoryNat m) :
    LayerDirectory (fun x => factorSchedule (q x) (d x) (k x) (r x) (c x) (m x) side) := by
  let B := factorBudgetDirectory hd hr hc hm
  let arm0 := factorMomentArm_dir hq hd hr hc hm (cst 0) side
  let newt0 := factorNewtonArm_dir hq hk (cst 0) B.roundPrecision
  have inner : LayerDirectory (fun x =>
      (factorMomentBank (q x) (d x) (k x) (r x) (c x) (m x) side).routeInto
        (factorNewtonBank (q x) (k x) (factorBudget (d x) (r x) (c x) (m x)).roundPrecision)
        (factorMomentGather (q x) (factorMomentArmWidth (q x) (d x) (r x) (c x) (m x) side))) := by
    refine (factorMomentBank_dir hq hd hk hr hc hm side).routeInto (factorNewtonBank_dir hq hk
      B.roundPrecision) ?_
    intro shape layer wire hs _ hw
    let F := (cst 3).mul (DirectoryNat.twoPow (hq.comp hs))
    let aw : DirectoryNat (fun x => factorMomentArmWidth (q (shape x)) (d (shape x)) (r (shape x))
      (c (shape x))
        (m (shape x)) side) := (arm0.width.comp hs).congr fun _ => rfl
    exact .copy (((hw.div F).mul aw).add (hw.mod F))
  refine inner.routeInto (LayerDirectory.source (recordWidth_dir hq)) ?_
  intro shape layer wire hs _ hw
  let n := DirectoryNat.twoPow (hq.comp hs)
  let nn := n.mul n
  let kk := hk.comp hs
  let pp := B.roundPrecision.comp hs
  let nw : DirectoryNat (fun x => factorNewtonArmWidth (q (shape x)) (k (shape x))
      (factorBudget (d (shape x)) (r (shape x)) (c (shape x)) (m (shape x))).roundPrecision) :=
    (newt0.width.comp hs).congr fun _ => rfl
  have g : DirectoryGate (fun x =>
      if wire x < 2 ^ q (shape x) * 2 ^ q (shape x) then
        (if wire x / 2 ^ q (shape x) < k (shape x) then
          AddressedGate.copy (wire x / 2 ^ q (shape x) * factorNewtonArmWidth (q (shape x))
            (k (shape x))
            (factorBudget (d (shape x)) (r (shape x)) (c (shape x)) (m (shape x))).roundPrecision +
            wire x % 2 ^ q (shape x))
        else if wire x / 2 ^ q (shape x) = k (shape x) then
          AddressedGate.constant (decide (wire x % 2 ^ q (shape x) =
            (factorBudget (d (shape x)) (r (shape x)) (c (shape x)) (m (shape x))).roundPrecision))
        else AddressedGate.constant false)
      else if wire x < 2 * (2 ^ q (shape x) * 2 ^ q (shape x)) then AddressedGate.constant false
      else AddressedGate.constant (decide (wire x - 2 * (2 ^ q (shape x) * 2 ^ q (shape x)) =
        (factorBudget (d (shape x)) (r (shape x)) (c (shape x)) (m (shape x))).roundPrecision))) :=
    .branch (hw.lt nn)
      (.branch ((hw.div n).lt kk) (.copy (((hw.div n).mul nw).add (hw.mod n)))
        (.branch ((hw.div n).eq kk) (DirectoryGate.test ((hw.mod n).eq pp)) (DirectoryGate.constant
          false)))
      (.branch (hw.lt ((cst 2).mul nn)) (DirectoryGate.constant false)
        (DirectoryGate.test ((hw.sub ((cst 2).mul nn)).eq pp)))
  exact g.equal fun x => rfl

end RelativizedClasses
