import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelLine.Avoid
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.PrimitiveDirs
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.UnaryDepth
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Bounds.ComposedDepth
import SchubertSandwich.AlgebraicAlgorithms.Neff.Contours.ContourArithmeticDepth
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Integer.GcdDepth
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Integer.GcdSchedule

/-! # Tests selection, line gadgets: directories and unary depths -/

namespace RelativizedClasses

open Complexity

/-! ## Gate-level route lemmas -/

/-- A block index and bit address determine a gate routing the replicated schedule's input. -/
theorem selBlockRoute_gate {width literals wire : List Bool → ℕ} (hw : DirectoryNat width)
    (hl : DirectoryNat literals) (hwire : DirectoryNat wire) {g : List Bool → ℕ → ℕ → AddressedGate}
    (hg : ∀ {b i : List Bool → ℕ}, DirectoryNat b → DirectoryNat i →
      DirectoryGate (fun x => g x (b x) (i x))) :
    DirectoryGate (fun x => selBlockRoute (width x) (literals x) (g x) (wire x)) :=
  .branch ((hwire.mod hw).lt hl) (hg (hwire.div hw) (hwire.mod hw)) (DirectoryGate.constant false)

/-- The word-sum router determines each addressed gate from the indexed source directory. -/
theorem selWordSumRoute_gate {q wire : List Bool → ℕ} (hq : UnaryFn q) (hwire : DirectoryNat wire)
    {g : List Bool → ℕ → ℕ → AddressedGate}
    (hg : ∀ {b i : List Bool → ℕ}, DirectoryNat b → DirectoryNat i →
      DirectoryGate (fun x => g x (b x) (i x))) :
    DirectoryGate (fun x => selWordSumRoute (q x) (g x) (wire x)) :=
  selBlockRoute_gate (carryAdderDirectory hq).width (carryAdderDirectory hq).literalCount hwire
    (fun hb hi => .branch (hi.lt (DirectoryNat.twoPow hq)) (hg hb hi) (DirectoryGate.constant
      false))

/-- A strided word's disjunction has a uniform directory from its source, offset and width. -/
theorem orWordDirectory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {offset : List Bool → ℕ} (ho : DirectoryNat offset) {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => orWord (S x) (offset x) (q x)) :=
  hS.routeInto (balancedDisjunctionDirectory hq)
    (fun {_shape _layer _wire} hs _ hw => .copy ((ho.comp hs).add hw))

/-! ## Depth lemmas -/

/-- Word subtraction has unary-computable depth from the word exponent. -/
theorem wordSubtractDepth_unary {q : List Bool → ℕ} (hq : UnaryFn q) :
    UnaryFn (fun x => (wordSubtractSchedule (q x)).depth) :=
  (((UnaryFn.const 2).mul hq).add (UnaryFn.const 10)).of_eq
    (fun x => (PolynomialSystems.Berkowitz.wordSubtractSchedule_depth (q x)).symm)

/-- The parallel derivative calculation has unary-computable depth. -/
theorem parallelDerivativeDepth_unary {q order : List Bool → ℕ} (hq : UnaryFn q) :
    UnaryFn (fun x => (parallelDerivativeSchedule (q x) (order x)).depth) := by
  have hz : UnaryFn (fun x => (bitSource (2 ^ q x * 2 ^ q x)).depth) := UnaryFn.const 0
  exact (wordProductSumsDepth_unary hq hz
    (fun x => wordProductFactorRoute (q x) (derivativeFactorGate (q x) (order x)))).add
    ((UnaryFn.const 1).add (.const 0))

/-- The affine line record has unary-computable depth from its shape parameters. -/
theorem lineRecordScheduleDepth_unary {q : List Bool → ℕ} (hq : UnaryFn q) (degree : List
    Bool → ℕ) :
    UnaryFn (fun x => (lineRecordSchedule (q x) (degree x)).depth) := by
  let c := UnaryFn.const
  have hneg : UnaryFn (fun x => (gaussianFractionNegationSchedule (q x)).depth) :=
    (c 0).add ((c 1).add (gaussianFractionDepth_unary hq .mul))
  have hframe : UnaryFn (fun x => (contourDisplacementFrame (q x)).depth) :=
    parallelPairDepth_unary
      (A := fun x => (bitSource (2 * (3 * 2 ^ q x))).routeInto (bitSource (3 * 2 ^ q x))
        (fun i => .copy (3 * 2 ^ q x + i)))
      (B := fun x => (bitSource (2 * (3 * 2 ^ q x))).routeInto (gaussianFractionNegationSchedule
        (q x))
        AddressedGate.copy)
      ((c 0).add ((c 1).add (c 0))) ((c 0).add ((c 1).add hneg))
  have hdisp : UnaryFn (fun x => (contourDisplacementSchedule (q x)).depth) :=
    hframe.add ((c 1).add (gaussianFractionDepth_unary hq .add))
  have hdir : UnaryFn (fun x => (lineDirectionFrame (q x)).depth) :=
    parallelPairDepth_unary
      (A := fun x => (bitSource (2 * (3 * 2 ^ q x))).routeInto (bitSource (3 * 2 ^ q x))
        AddressedGate.copy)
      (B := fun x => (bitSource (2 * (3 * 2 ^ q x))).routeInto (contourDisplacementSchedule (q x))
        AddressedGate.copy)
      ((c 0).add ((c 1).add (c 0))) ((c 0).add ((c 1).add hdisp))
  have hsrc : UnaryFn (fun x => (gaussianFractionSource (q x)).depth) := c 0
  have haff : UnaryFn (fun x => (affinePolynomialSchedule (q x)).depth) :=
    (wordProductSumsDepth_unary hq hsrc (fun x => wordProductFactorRoute (q x) (affineWordOperand
      (q x)))).add
      ((c 1).add (c 0))
  have hline : UnaryFn (fun x => (lineAffineSchedule (q x)).depth) := hdir.add ((c 1).add haff)
  have hrec : UnaryFn (fun x => (lineRecordFrame (q x)).depth) :=
    parallelPairDepth_unary
      (A := fun x => (bitSource (scaledPolynomialRecordWidth (q x) + 2 * (3 * 2 ^ q x))).routeInto
        (bitSource (scaledPolynomialRecordWidth (q x))) AddressedGate.copy)
      (B := fun x => (bitSource (scaledPolynomialRecordWidth (q x) + 2 * (3 * 2 ^ q x))).routeInto
        (lineAffineSchedule (q x)) (fun i => .copy (scaledPolynomialRecordWidth (q x) + i)))
      ((c 0).add ((c 1).add (c 0))) ((c 0).add ((c 1).add hline))
  exact hrec.add ((c 1).add (homogeneousComposeDepth_unary hq degree))

/-! ## The correction schedule -/

section Corr

variable {q : List Bool → ℕ} (hq : UnaryFn q)
include hq

/-- The two coefficient nonzero flag blocks have a uniform directory. -/
theorem corrFlagsDirectory : LayerDirectory (fun x => corrFlags (q x)) :=
  let c := DirectoryNat.constant
  let n := DirectoryNat.twoPow hq
  flagBankDirectory (LayerDirectory.source ((c 2).mul (n.mul n))) (c 0) n ((c 2).mul n) hq

/-- The suffix-disjunction bank has a uniform directory. -/
theorem corrSuffixDirectory : LayerDirectory (fun x => corrSuffix (q x)) := by
  let n := DirectoryNat.twoPow hq
  refine (corrFlagsDirectory hq).routeInto ((balancedDisjunctionDirectory hq).replicate n) ?_
  intro shape layer wire hs _ hw
  let ns := n.comp hs
  exact selBlockRoute_gate ns ns hw
    (fun hb hi => .branch (hb.le hi) (.copy (hi.mul ns)) (DirectoryGate.constant false))

/-- The two tests of evaluation at one have a uniform directory. -/
theorem corrOnesDirectory : LayerDirectory (fun x => corrOnes (q x)) := by
  let c := DirectoryNat.constant
  let n := DirectoryNat.twoPow hq
  let S := wordSumDirectory hq
  have sums : LayerDirectory (fun x => corrSums (q x)) := by
    refine (LayerDirectory.source ((c 2).mul (n.mul n))).routeInto (S.replicate (c 2)) ?_
    intro shape layer wire hs _ hw
    let ns := n.comp hs
    exact selBlockRoute_gate (S.width.comp hs) (S.literalCount.comp hs) hw
      (fun hb hi => selWordSumRoute_gate (hq.comp hs) hi
        (fun hb2 hi2 => .copy ((hb.mul (ns.mul ns)).add ((hb2.mul ns).add hi2))))
  exact flagBankDirectory sums (c 0) S.width (c 2) hq

/-- The variation-correction schedule has a uniform directory. -/
theorem corrScheduleDirectory : LayerDirectory (fun x => corrSchedule (q x)) := by
  let c := DirectoryNat.constant
  let n := DirectoryNat.twoPow hq
  let suffix := corrSuffixDirectory hq
  let flags := corrFlagsDirectory hq
  have bank : LayerDirectory (fun x => corrBank (q x)) :=
    suffix.parallelPair (flags.parallelPair (corrOnesDirectory hq))
  have g1 : LayerDirectory (fun x => gateLayer (corrBank (q x)) (2 * 2 ^ q x + 3)
      (corrGate1 (q x) (corrSuffix (q x)).resultCount (corrFlags (q x)).resultCount)) := by
    refine gateLayerDirectory bank (((c 2).mul n).add (c 3)) ?_
    intro shape layer wire hs _ hw
    let ns := n.comp hs
    let RS := suffix.resultCount.comp hs
    let RF := flags.resultCount.comp hs
    exact .branch (hw.lt ns) (.neg (hw.mul ns))
      (.branch (hw.lt ((c 2).mul ns)) (.copy (RS.add (((hw.sub ns).add ns).mul ns)))
        (.branch (hw.eq ((c 2).mul ns)) (.copy ((c 0).mul ns))
          (.branch (hw.eq (((c 2).mul ns).add (c 1)))
            (.disj (RS.add ((c 0).mul ns)) (RS.add (((c 0).add ns).mul ns)))
            (.disj (RS.add (RF.add ((c 0).mul ns))) (RS.add (RF.add ((c 1).mul ns)))))))
  have g2 : LayerDirectory (fun x => gateLayer (gateLayer (corrBank (q x)) (2 * 2 ^ q x + 3)
      (corrGate1 (q x) (corrSuffix (q x)).resultCount (corrFlags (q x)).resultCount)) (2 ^ q x + 2)
      (corrGate2 (q x))) := by
    refine gateLayerDirectory g1 (n.add (c 2)) ?_
    intro shape layer wire hs _ hw
    let ns := n.comp hs
    exact .branch (hw.lt ns) (.conj hw (ns.add hw))
      (.conj ((c 2).mul ns) ((((c 2).mul ns).add (c 1)).add (hw.sub ns)))
  have g3 := gateLayerDirectory g2 ((c 2).mul n) (route := fun x => corrGate3 (q x))
    (fun {shape _layer _wire} hs _ hw => .conj (hw.mod (n.comp hs)) ((n.comp hs).add (hw.div
      (n.comp hs))))
  exact flagBankDirectory g3 (c 0) n (c 2) hq

/-- The variation-correction schedule has unary-computable depth. -/
theorem corrScheduleDepth_unary : UnaryFn (fun x => (corrSchedule (q x)).depth) := by
  let c := UnaryFn.const
  have flags : UnaryFn (fun x => (corrFlags (q x)).depth) := (c 0).add ((c 1).add hq)
  have suffix : UnaryFn (fun x => (corrSuffix (q x)).depth) := flags.add ((c 1).add hq)
  have sums : UnaryFn (fun x => (corrSums (q x)).depth) := (c 0).add ((c 1).add
    (wordSumDepth_unary hq))
  have ones : UnaryFn (fun x => (corrOnes (q x)).depth) := sums.add ((c 1).add hq)
  have inner : UnaryFn (fun x => ((corrFlags (q x)).parallelPair (corrOnes (q x))).depth) :=
    parallelPairDepth_unary flags ones
  have bank : UnaryFn (fun x => (corrBank (q x)).depth) := parallelPairDepth_unary suffix inner
  exact ((((bank.add ((c 1).add (c 0))).add ((c 1).add (c 0))).add ((c 1).add (c 0)))).add
    ((c 1).add hq)

end Corr

/-! ## The variation gadget -/

section Var

variable {core : ℕ → ℕ → LayerSchedule} {budget : ℕ → ℕ → ℕ}
  (hcore : IntegerSturmUnitSchedule core budget) {q degree : List Bool → ℕ} (hq : UnaryFn q)
  (hd : DirectoryNat degree)
include hcore hq hd

/-- Uniform Sturm and correction stages give a uniform contour-variation schedule. -/
theorem lineVariationScheduleDirectory :
    LayerDirectory (fun x => lineVariationSchedule core (q x) (degree x)) := by
  let c := DirectoryNat.constant
  let n := DirectoryNat.twoPow hq
  let C := hcore.directory hq hd
  let WS := PolynomialSystems.Berkowitz.wordSubtractDirectory hq
  have pair : LayerDirectory (fun x => varPair core (q x) (degree x)) :=
    C.parallelPair (corrScheduleDirectory hq)
  have stage : LayerDirectory (fun x => varStage core (q x) (degree x)) :=
    (lineRecordScheduleDirectory hq hd).routeInto pair (fun {_shape _layer _wire} _ _ hw =>
      .copy hw)
  have sub : LayerDirectory (fun x => varSub core (q x) (degree x)) := by
    refine stage.routeInto (WS.replicate (c 2)) ?_
    intro shape layer wire hs _ hw
    let ns := n.comp hs
    exact selBlockRoute_gate (WS.width.comp hs) (WS.literalCount.comp hs) hw
      (fun hb hi => .branch (hi.lt ns) (.copy ((hb.mul ns).add hi))
        (.branch (hi.eq ns) (.copy ((C.resultCount.comp hs).add (hb.mul ns)))
          (DirectoryGate.constant false)))
  refine gateLayerDirectory sub ((c 2).mul n) ?_
  intro shape layer wire hs _ hw
  let ns := n.comp hs
  exact .copy (((hw.div ns).mul (WS.width.comp hs)).add (hw.mod ns))

/-- The contour-variation depth is unary-computable from the Sturm depth and word exponent. -/
theorem lineVariationScheduleDepth_unary :
    UnaryFn (fun x => (lineVariationSchedule core (q x) (degree x)).depth) := by
  let c := UnaryFn.const
  have pair : UnaryFn (fun x => (varPair core (q x) (degree x)).depth) :=
    parallelPairDepth_unary (hcore.depth hq hd) (corrScheduleDepth_unary hq)
  have stage : UnaryFn (fun x => (varStage core (q x) (degree x)).depth) :=
    (lineRecordScheduleDepth_unary hq degree).add ((c 1).add pair)
  have sub : UnaryFn (fun x => (varSub core (q x) (degree x)).depth) :=
    stage.add ((c 1).add (wordSubtractDepth_unary hq))
  exact sub.add ((c 1).add (c 0))

end Var

/-! ## The gcd plane -/

section Gcd

variable {q size : List Bool → ℕ} (hq : UnaryFn q) (hs : DirectoryNat size)
include hq hs

/-- The segment gcd circuit has a uniform directory. -/
theorem avoidGcdScheduleDirectory : LayerDirectory (fun x => avoidGcdSchedule (q x) (size x)) := by
  let c := DirectoryNat.constant
  let n := DirectoryNat.twoPow hq
  let G := integerGcdDirectory hq hs
  have zero : LayerDirectory (fun x => avoidZero (q x)) := by
    refine (corrFlagsDirectory hq).routeInto ((balancedDisjunctionDirectory hq).replicate (c 2)) ?_
    intro shape layer wire hsh _ hw
    let ns := n.comp hsh
    exact selBlockRoute_gate ns ns hw (fun hb hi => .copy (((hb.mul ns).add hi).mul ns))
  have bank : LayerDirectory (fun x => avoidMuxBank (q x) (size x)) :=
    G.parallelPair (zero.parallelPair (LayerDirectory.source ((c 2).mul (n.mul n))))
  have m1 : LayerDirectory (fun x => gateLayer (avoidMuxBank (q x) (size x))
      (3 * (2 ^ q x * 2 ^ q x) + 3)
      (muxGate1 (q x) (integerGcdSchedule (q x) (size x)).resultCount (avoidZero
        (q x)).resultCount)) := by
    refine gateLayerDirectory bank (((c 3).mul (n.mul n)).add (c 3)) ?_
    intro shape layer wire hsh _ hw
    let ns := n.comp hsh
    let N := ns.mul ns
    let RG := G.resultCount.comp hsh
    let RZ := zero.resultCount.comp hsh
    exact .branch (hw.lt N) (.copy hw)
      (.branch (hw.lt ((c 3).mul N)) (.copy (RG.add (RZ.add (hw.sub N))))
        (.branch (hw.eq ((c 3).mul N)) (.conj (RG.add ((c 0).mul ns)) (RG.add ((c 1).mul ns)))
          (.branch (hw.eq (((c 3).mul N).add (c 1))) (.neg (RG.add ((c 1).mul ns)))
            (.neg (RG.add ((c 0).mul ns))))))
  have m2 := gateLayerDirectory m1 ((c 3).mul (n.mul n)) (route := fun x => muxGate2 (q x))
    (fun {shape _layer _wire} hsh _ hw =>
      let N := (n.comp hsh).mul (n.comp hsh)
      .branch (hw.lt N) (.conj ((c 3).mul N) hw)
        (.branch (hw.lt ((c 2).mul N)) (.conj (((c 3).mul N).add (c 1)) hw)
          (.conj (((c 3).mul N).add (c 2)) hw)))
  have m3 := gateLayerDirectory m2 ((c 2).mul (n.mul n)) (route := fun x => muxGate3 (q x))
    (fun {shape _layer _wire} hsh _ hw =>
      let N := (n.comp hsh).mul (n.comp hsh)
      .branch (hw.lt N) (.disj hw (N.add hw)) (.copy (N.add hw)))
  exact gateLayerDirectory m3 (n.mul n) (route := fun x => muxGate4 (q x))
    (fun {shape _layer _wire} hsh _ hw =>
      let N := (n.comp hsh).mul (n.comp hsh)
      .disj hw (N.add hw))

/-- The segment gcd schedule has unary-computable depth. -/
theorem avoidGcdScheduleDepth_unary : UnaryFn (fun x => (avoidGcdSchedule (q x) (size
    x)).depth) := by
  let c := UnaryFn.const
  have flags : UnaryFn (fun x => (corrFlags (q x)).depth) := (c 0).add ((c 1).add hq)
  have zero : UnaryFn (fun x => (avoidZero (q x)).depth) := flags.add ((c 1).add hq)
  have inner : UnaryFn (fun x => ((avoidZero (q x)).parallelPair (pairSource (q x))).depth) :=
    parallelPairDepth_unary zero (c 0)
  have bank : UnaryFn (fun x => (avoidMuxBank (q x) (size x)).depth) :=
    parallelPairDepth_unary (integerGcdDepth_unary hq hs) inner
  exact (((bank.add ((c 1).add (c 0))).add ((c 1).add (c 0))).add ((c 1).add (c 0))).add
    ((c 1).add (c 0))

end Gcd

/-! ## The segment test -/

section Avoid

variable {core : ℕ → ℕ → LayerSchedule} {budget : ℕ → ℕ → ℕ}
  (hcore : IntegerSturmUnitSchedule core budget) {q degree : List Bool → ℕ} (hq : UnaryFn q)
  (hd : DirectoryNat degree)
include hcore hq hd

/-- The avoidance test bank has a uniform directory for the Sturm comparison and endpoint tests. -/
theorem avoidBankDirectory : LayerDirectory (fun x => avoidBank core (q x) (degree x)) := by
  let c := DirectoryNat.constant
  let n := DirectoryNat.twoPow hq
  let src := LayerDirectory.source (n.mul n)
  have pair : LayerDirectory (fun x => avoidPairSchedule (q x)) :=
    src.parallelPair (parallelDerivativeDirectory hq (c 1))
  have coreD : LayerDirectory (fun x => avoidCore core (q x) (degree x)) :=
    pair.routeInto (hcore.directory hq hd) (fun {_shape _layer _wire} _ _ hw => .copy hw)
  have cmp : LayerDirectory (fun x => avoidCmp core (q x) (degree x)) := by
    refine coreD.routeInto (PolynomialSystems.Berkowitz.wordSubtractDirectory hq) ?_
    intro shape layer wire hsh _ hw
    let ns := n.comp hsh
    exact .branch (hw.lt ns) (.copy (ns.add hw)) (.copy (hw.sub ns))
  have z0 : LayerDirectory (fun x => avoidZ0 (q x)) := orWordDirectory src (c 0) hq
  have sum : LayerDirectory (fun x => (bitSource (2 ^ q x * 2 ^ q x)).routeInto (wordSumSchedule
    (q x))
      (selWordSumRoute (q x) (fun b i => .copy (b * 2 ^ q x + i)))) := by
    refine src.routeInto (wordSumDirectory hq) ?_
    intro shape layer wire hsh _ hw
    exact selWordSumRoute_gate (hq.comp hsh) hw (fun hb hi => .copy ((hb.mul (n.comp hsh)).add hi))
  have z1 : LayerDirectory (fun x => avoidZ1 (q x)) := orWordDirectory sum (c 0) hq
  exact cmp.parallelPair (z0.parallelPair z1)

/-- The segment root-avoidance circuit has a uniform directory. -/
theorem lineAvoidScheduleDirectory :
    LayerDirectory (fun x => lineAvoidSchedule core (q x) (degree x)) := by
  let c := DirectoryNat.constant
  let n := DirectoryNat.twoPow hq
  let bank := avoidBankDirectory hcore hq hd
  have cmpRC : DirectoryNat (fun x => (avoidCmp core (q x) (degree x)).resultCount) :=
    (PolynomialSystems.Berkowitz.wordSubtractDirectory hq).resultCount
  have stage : LayerDirectory (fun x => (avoidGcdSchedule (q x) (2 * degree x)).routeInto
      (avoidBank core (q x) (degree x)) AddressedGate.copy) :=
    (avoidGcdScheduleDirectory hq ((c 2).mul hd)).routeInto bank
      (fun {_shape _layer _wire} _ _ hw => .copy hw)
  have f1 := gateLayerDirectory stage (c 2)
    (route := fun x => avoidGate1 (q x) (avoidCmp core (q x) (degree x)).resultCount)
    (fun {shape _layer _wire} hsh _ hw =>
      .branch (hw.eq (c 0)) (.conj ((cmpRC.comp hsh).add (c 0)) ((cmpRC.comp hsh).add (c 1)))
        (.neg ((n.comp hsh).sub (c 1))))
  have f2 := gateLayerDirectory f1 (c 1) (route := fun _ _ => AddressedGate.conj 0 1)
    (fun {_shape _layer _wire} _ _ _ => .conj (c 0) (c 1))
  exact (lineRecordScheduleDirectory hq hd).routeInto f2 (fun {_shape _layer _wire} _ _ hw =>
    .copy hw)

/-- The segment root-avoidance circuit has unary-computable depth. -/
theorem lineAvoidScheduleDepth_unary :
    UnaryFn (fun x => (lineAvoidSchedule core (q x) (degree x)).depth) := by
  let c := UnaryFn.const
  have pair : UnaryFn (fun x => (avoidPairSchedule (q x)).depth) :=
    parallelPairDepth_unary (A := fun x => bitSource (2 ^ q x * 2 ^ q x))
      (B := fun x => parallelDerivativeSchedule (q x) 1) (c 0) (parallelDerivativeDepth_unary hq)
  have coreD : UnaryFn (fun x => (avoidCore core (q x) (degree x)).depth) :=
    pair.add ((c 1).add (hcore.depth hq hd))
  have cmp : UnaryFn (fun x => (avoidCmp core (q x) (degree x)).depth) :=
    coreD.add ((c 1).add (wordSubtractDepth_unary hq))
  have z0 : UnaryFn (fun x => (avoidZ0 (q x)).depth) := (c 0).add ((c 1).add hq)
  have z1 : UnaryFn (fun x => (avoidZ1 (q x)).depth) :=
    ((c 0).add ((c 1).add (wordSumDepth_unary hq))).add ((c 1).add hq)
  have zz : UnaryFn (fun x => ((avoidZ0 (q x)).parallelPair (avoidZ1 (q x))).depth) :=
    parallelPairDepth_unary z0 z1
  have bank : UnaryFn (fun x => (avoidBank core (q x) (degree x)).depth) := parallelPairDepth_unary
    cmp zz
  have gcd := avoidGcdScheduleDepth_unary hq ((DirectoryNat.constant 2).mul hd)
  have test : UnaryFn (fun x => (avoidTest core (q x) (degree x)).depth) :=
    ((gcd.add ((c 1).add bank)).add ((c 1).add (c 0))).add ((c 1).add (c 0))
  exact (lineRecordScheduleDepth_unary hq degree).add ((c 1).add test)

end Avoid

end RelativizedClasses
