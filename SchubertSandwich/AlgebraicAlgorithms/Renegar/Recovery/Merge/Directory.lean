import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Merge.Core
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.MergeNetwork.PairDirectory

/-! # Directory for one shared-word chart tensor merge -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- The tensor query frame has a polynomial-time directory on the two child layouts and level. -/
theorem recoveryTensorQueryFrameDirectory {L : List Bool → SignMergePairLayout} {k : List Bool → ℕ}
    (hq : UnaryFn (fun x => (L x).q)) (hk : UnaryFn k) (hs : DirectoryNat (fun x => (L x).slots))
    (hp : DirectoryNat (fun x => (L x).patternBits)) (he : DirectoryNat (fun x => (L x).queryBits))
    (ha : DirectoryNat (fun x => (L x).auxBits)) :
    LayerDirectory (fun x => recoveryTensorQueryFrame (L x) (k x)) := by
  let c := DirectoryNat.constant
  let N := DirectoryNat.twoPow hq
  let W := (N.mul N).mul N
  let p := hs.mul (hp.add (c 1))
  let e := hs.mul (he.add (c 1))
  let child := p.add e
  let input := ((c 2).mul child).add ha
  let seed := LayerDirectory.source input
  let A := recoveryMatrixFrameDirectory seed hq hk hs (recoveryChildFieldsDirectory hs hp he (c 0))
  let B := recoveryMatrixFrameDirectory A hq hk hs (recoveryChildFieldsDirectory hs hp he
    (W.add child))
  let K := signTensorWordMatrixDirectory hq hs hs
  have hT : LayerDirectory (fun x => recoveryTensorMatrixFrame (L x) (k x)) := by
    apply B.routeCarryAlong K input
    · intro shape layer wire hShape _ hw
      let n := W.comp hShape
      exact .branch (hw.lt n) (.copy (n.add hw)) (.copy (hw.sub n))
    · intro shape layer wire hShape _ hw
      exact .copy (((c 2).mul (W.comp hShape)).add hw)
  let Q := signTensorPayloadDirectory hs hs he he
  apply hT.routeCarryAlong Q ((W.add input).add (c 1))
  · intro shape layer wire hShape _ hw
    let first := (K.width.add p).comp hShape
    let edge := e.comp hShape
    exact .branch (hw.lt edge) (.copy (first.add hw))
      (.copy ((first.add (child.comp hShape)).add (hw.sub edge)))
  · intro shape layer wire hShape _ hw
    let n := W.comp hShape
    exact .branch (hw.lt n) (.copy hw)
      (.branch (hw.lt ((W.add input).comp hShape)) (.copy ((K.width.comp hShape).add (hw.sub n)))
        (.constant false))

/-- The tensor Cramer packing stage has a polynomial-time directory on the compact merge and word
addresses. -/
theorem recoveryTensorCramerDirectory {L : List Bool → SignMergePairLayout}
    {k t c m D first wordStart : List Bool → ℕ}
    (hq : UnaryFn (fun x => (L x).q)) (hk : UnaryFn k) (ht : UnaryFn t) (hc : UnaryFn c)
    (hs : DirectoryNat (fun x => (L x).slots))
    (hp : DirectoryNat (fun x => (L x).patternBits)) (he : DirectoryNat (fun x => (L x).queryBits))
    (ha : DirectoryNat (fun x => (L x).auxBits))
    (hm : DirectoryNat m) (hD : DirectoryNat D) (hf : DirectoryNat first) (hw : DirectoryNat
      wordStart) :
    LayerDirectory (fun x => recoveryTensorCramer (L x) (k x) (t x) (c x) (m x) (D x) (first x)
      (wordStart x)) := by
  let num := DirectoryNat.constant
  let N := DirectoryNat.twoPow hq
  let W := (N.mul N).mul N
  let p := hs.mul (hp.add (num 1))
  let e := hs.mul (he.add (num 1))
  let both := (num 2).mul (p.add e)
  let input := both.add ha
  let T := recoveryTensorQueryFrameDirectory hq hk hs hp he ha
  let Q := signTensorPayloadDirectory hs hs he he
  let pad := Q.width.add (W.add input)
  let square := hs.mul hs
  let exponentWidth := he.add he
  let stride := exponentWidth.add (num 1)
  refine recoveryPreparedCramerDirectory T hq ht hc hm hD Q.width
    (Q.width.add (W.add (both.add hw))) ?_ ?_
  · intro shape row hShape hr
    exact DirectoryNat.branch (hr.lt (square.comp hShape)) (hr.mul (stride.comp hShape))
      (pad.comp hShape)
  · intro shape row bit hShape hr hb
    let begin := (num 2).mul (hf.comp hShape)
    let localBit := hb.sub begin
    exact DirectoryNat.branch ((hr.lt (square.comp hShape)).and
      ((begin.le hb).and (localBit.lt (exponentWidth.comp hShape))))
      (((hr.mul (stride.comp hShape)).add (num 1)).add localBit) (pad.comp hShape)

/-- The complete two-child recovery merge has a polynomial-time directory. -/
theorem recoveryTensorPairDirectory {L : List Bool → SignMergePairLayout}
    {k t c m D first wordStart : List Bool → ℕ}
    (hq : UnaryFn (fun x => (L x).q)) (hk : UnaryFn k) (ht : UnaryFn t) (hc : UnaryFn c)
    (hs : DirectoryNat (fun x => (L x).slots))
    (hp : DirectoryNat (fun x => (L x).patternBits)) (he : DirectoryNat (fun x => (L x).queryBits))
    (ha : DirectoryNat (fun x => (L x).auxBits))
    (hm : DirectoryNat m) (hD : DirectoryNat D) (hf : DirectoryNat first) (hw : DirectoryNat
      wordStart) :
    LayerDirectory (fun x => recoveryTensorPair (L x) (k x) (t x) (c x) (m x) (D x) (first x)
      (wordStart x)) :=
  signMergePairScheduleDirectory hq hs hp he ha (recoveryTensorCramerDirectory hq hk ht hc hs hp
    he ha hm hD hf hw)
    (fun _ _ h => .copy h)

end RelativizedClasses
