import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.OuterPencil.ParamFrame
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.OuterPencil.ComposeRetained

/-! # The chart, saved atoms and unnormalized parameter in one terminal frame -/

namespace RelativizedClasses

open PolynomialSystems Complexity

/-- Keep the original chart and atom addresses, then append the parameter prefix. -/
def outerPencilParameterGather (coreCount workerWidth portWidth extra wire : ℕ) : AddressedGate :=
  if wire < coreCount then .copy wire
  else if wire < coreCount + extra then .copy (workerWidth + (wire - coreCount))
  else .copy (portWidth + (wire - (coreCount + extra)))

/-- Run one outer resultant and save the raw parameter at the chart port. -/
noncomputable abbrev outerPencilParameterWorker
    (q n b base degree sampleBits outer inner lift direction order width : ℕ) : LayerSchedule :=
  let count := base ^ (n + 2 + (b + 2))
  let detWidth := integerGridDeterminantWidth count sampleBits
  let raw := outerPencilResultantSchedule (bitSource (projectedChartPrefix q)) q (n + 1) b base
    degree sampleBits
  resultantChartParameterFrame raw q n b base outer inner lift direction
    (parallelDivisionSchedule q detWidth).width order width

/-- Output the original chart, the selected atom slice and the raw parameter, in that order. -/
noncomputable abbrev outerPencilChartWithParameter (S : LayerSchedule)
    (q n b base degree sampleBits outer inner lift direction order width sideBase extra : ℕ)
      : LayerSchedule :=
  let T := outerPencilParameterWorker q n b base degree sampleBits outer inner lift direction
    order width
  let port := projectedChartPort q (n + 1) (base ^ (b + 1)) base order width
  let count := (n + 1) * projectedChartPrefix q
  let carry := S.routeInto (T.carryAlong extra) (T.carryRoute AddressedGate.copy
    (fun i => .copy (sideBase + i)))
  carry.routeInto (bitSource (count + extra + projectedChartPrefix q))
    (outerPencilParameterGather count T.width port.width extra)

/-- Both the saved slice and the final parameter prefix have a compact directory. -/
theorem outerPencilChartWithParameterDirectory {S : List Bool → LayerSchedule}
    {q n b base degree sampleBits outer inner lift direction order width sideBase extra
      : List Bool → ℕ}
    (hS : LayerDirectory S) (hq : UnaryFn q) (hn : UnaryFn n) (hb : UnaryFn b)
    (hBase : DirectoryNat base) (hDegree : DirectoryNat degree) (hSample : DirectoryNat sampleBits)
    (ho : DirectoryNat outer) (hi : DirectoryNat inner) (hl : DirectoryNat lift)
    (hd : DirectoryNat direction) (hm : DirectoryNat order) (hw : DirectoryNat width)
    (hSide : DirectoryNat sideBase) (hExtra : DirectoryNat extra) :
    LayerDirectory (fun x => outerPencilChartWithParameter (S x) (q x) (n x) (b x) (base x)
      (degree x) (sampleBits x) (outer x) (inner x) (lift x) (direction x) (order x) (width x)
      (sideBase x) (extra x)) := by
  let N := DirectoryNat.twoPow hq
  let W := N.mul N
  let coords := DirectoryNat.ofUnary (hn.add (.const 1))
  let count := coords.mul W
  let detCount := hBase.powUnary (((hn.add (.const 1)).add (.const 1)).add (hb.add (.const 2)))
  let detWidth := ((detCount.add (detCount.mul detCount)).add hSample).mul detCount
  let raw := outerPencilResultantDirectory (LayerDirectory.source W) hq (hn.add (.const 1)) hb
    hBase hDegree hSample
  let T := resultantChartParameterFrame_directory raw hq hn hb hBase ho hi hl hd
    (parallelDivisionDirectory hq detWidth).width hm hw
  let port := (projectedChartPort_directory hq coords (hBase.powUnary (hb.add (.const 1)))
    hBase hm hw).width
  let carry := hS.routeCarryAlong T hExtra (core := fun _ => AddressedGate.copy)
    (hold := fun x i => .copy (sideBase x + i)) (fun _ _ hi => .copy hi)
    (fun hf _ hi => .copy ((hSide.comp hf).add hi))
  apply carry.routeInto (LayerDirectory.source ((count.add hExtra).add W))
  intro shape layer wire hf _ hi
  let k := count.comp hf
  let last := k.add (hExtra.comp hf)
  exact .branch (hi.lt k) (.copy hi)
    (.branch (hi.lt last) (.copy ((T.width.comp hf).add (hi.sub k)))
      (.copy ((port.comp hf).add (hi.sub last))))

end RelativizedClasses
