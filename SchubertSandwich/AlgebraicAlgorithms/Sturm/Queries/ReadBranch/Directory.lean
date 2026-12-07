import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.ReadBranch.Schedule

/-! # The specialized endpoint branch has a compact layer directory -/

namespace RelativizedClasses

open Complexity

namespace SturmProjectionBranch

/-- All guards, pivot metadata, factor selections, and variations are addressed in compact form. -/
theorem scheduleDirectory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {B : List Bool → SturmProjectionBranch} (hq : UnaryFn (fun x => (B x).q))
    (hb : DirectoryNat (fun x => (B x).base)) (hm : DirectoryNat (fun x => (B x).leftDegree))
    (hn : DirectoryNat (fun x => (B x).rightDegree))
    (hC : SturmEndpointColumnDirectory (fun x => (B x).columns)) :
    LayerDirectory (fun x => (B x).schedule (S x)) := by
  let c := DirectoryNat.constant
  let n := DirectoryNat.twoPow hq
  let width := (DirectoryNat.twoPow ((hq.add hq).add hq)).mul (c 2)
  let ranks := n.mul n
  let twoN := (c 2).mul n
  let D := sturmProjectionDegreeGuardsDirectory (LayerDirectory.source hS.width) hq hb hC
  have hD : LayerDirectory (fun x => (B x).degreeFrame (S x)) :=
    hS.routeCarryAlong D hS.width (fun _ _ hi => .copy hi) (fun _ _ hi => .copy hi)
  let base := D.width.add hb
  let leftGuard := n.sub (hm.add (c 1))
  let rightGuard := (firstPassingDirectory hq).width.add (n.sub (hn.add (c 1)))
  let R := sturmProjectionPivotRanksDirectory (LayerDirectory.source hD.width) hq base hm hC
  have hP : LayerDirectory (fun x => (B x).pivotFrame (S x)) := by
    unfold pivotFrame
    apply hD.routeCarryAlong R (width.add (c 6)) (fun _ _ hi => .copy hi)
    intro shape layer wire hs _ hi
    let N := n.comp hs
    let W := width.comp hs
    let edge := W.add (c 4)
    let t := hi.div (c 2)
    let u := N.sub (((t.div N).div N).add (c 1))
    let v := N.sub (((t.div N).mod N).add (c 1))
    let w := N.sub ((t.mod N).add (c 1))
    let localSign := sturmProjectionSignRoute_directory (base.comp hs)
      (hC.localLeading hs u v w) (hi.mod (c 2))
    let leading := sturmProjectionLeadingRouteDirectory base hC hs (c 0) (hi.sub W)
    have guard : DirectoryNat
        (fun x => (B (shape x)).guardAddress (decide (wire x = (B (shape x)).localWidth + 5))) := by
      apply (DirectoryNat.branch (hi.eq (W.add (c 5))) (rightGuard.comp hs) (leftGuard.comp
        hs)).congr
      intro x
      by_cases h : wire x = (B (shape x)).localWidth + 5
      · simp only [h, ite_true, decide_true, guardAddress]
      · simp only [ite_eq_right h, decide_eq_false h, Bool.false_eq_true, ite_false, Nat.zero_add,
        guardAddress]
    exact .branch (hi.lt W) localSign (.branch (hi.lt edge) leading (.copy guard))
  let F := sturmLocalGatherDirectory (LayerDirectory.source hP.width) hq (c 0) R.width
  have hF : LayerDirectory (fun x => (B x).factorFrame (S x)) := by
    unfold factorFrame
    apply hP.routeCarryAlong F (ranks.add (c 6)) (fun _ _ hi => .copy hi)
    intro shape layer wire hs _ hi
    let bound := ranks.comp hs
    let offset := (R.width.add width).comp hs
    exact .branch (hi.lt bound) (.copy hi) (.copy (offset.add (hi.sub bound)))
  let M := sturmPivotMetadataDirectory (LayerDirectory.source hF.width) hq F.width
  have hM : LayerDirectory (fun x => (B x).endpointFrame (S x)) := by
    unfold endpointFrame
    apply hF.routeCarryAlong M (twoN.add (c 6)) (fun _ _ hi => .copy hi)
    intro shape layer wire hs _ hi
    let bound := twoN.comp hs
    let offset := (F.width.add ranks).comp hs
    exact .branch (hi.lt bound)
      (.branch (((hi.div (c 2)).add (c 2)).lt (n.comp hs)) (.copy hi) (DirectoryGate.constant
        false))
      (.copy (offset.add (hi.sub bound)))
  have hi : SturmBitAddress (fun x => ((B x).endpointRegisters (S x)).initial) :=
    fun hs hw => ((M.width.comp hs).add ((twoN.comp hs).add hw))
  have hp : SturmBitAddress (fun x => ((B x).endpointRegisters (S x)).parity) :=
    fun _ hw => (((c 2).mul hw).add (c 1))
  have hf : SturmBitAddress (fun x => ((B x).endpointRegisters (S x)).factors) :=
    fun hs hw => (M.width.comp hs).add hw
  have ha : SturmBitAddress (fun x => ((B x).endpointRegisters (S x)).active) :=
    fun _ hw => (c 2).mul hw
  exact sturmGuardedEndpointWordDirectory hM hq hi hp hf ha
    (M.width.add (twoN.add (c 4))) (M.width.add (twoN.add (c 5)))

end SturmProjectionBranch

end RelativizedClasses
