import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.MergeNetwork.Pair

/-! # Compact addresses for the fixed-capacity pair merge -/

namespace RelativizedClasses

open Complexity

private theorem signMergePairSlicesDirectory {base stride slice : List Bool → ℕ}
    (hb : DirectoryNat base) (hd : DirectoryNat stride) (hs : DirectoryNat slice) :
    DirectoryRouter (fun x _ i => signMergePairSlices (base x) (stride x) (slice x) i) := by
  intro shape layer wire hShape _ hWire
  let b := hb.comp hShape
  let d := hd.comp hShape
  let s := hs.comp hShape
  exact .branch (hWire.lt s) (.copy (b.add hWire))
    (.copy ((b.add d).add (hWire.sub s)))

/-- Compose the moment, tensor, stable compression and output routing directories for a
fixed-capacity pair. -/
theorem signMergePairScheduleDirectory {L : List Bool → SignMergePairLayout}
    (hq : UnaryFn (fun x => (L x).q)) (hs : DirectoryNat (fun x => (L x).slots))
    (hp : DirectoryNat (fun x => (L x).patternBits)) (hn : DirectoryNat (fun x => (L x).queryBits))
    (ha : DirectoryNat (fun x => (L x).auxBits)) {M : List Bool → LayerSchedule}
      (hm : LayerDirectory M)
    {route : List Bool → ℕ → AddressedGate}
    (hRoute : DirectoryRouter (fun x _ i => route x i)) :
    LayerDirectory (fun x => signMergePairSchedule (L x) (M x) (route x)) := by
  let n := DirectoryNat.twoPow hq
  let one := DirectoryNat.constant 1
  let two := DirectoryNat.constant 2
  let capacity := hs.mul hs
  let pBits := (hp.add hp).add one
  let qBits := (hn.add hn).add one
  let P := signTensorPayloadDirectory hs hs hp hp
  let Q := signTensorPayloadDirectory hs hs hn hn
  let pChild := hs.mul (hp.add one)
  let qChild := hs.mul (hn.add one)
  let children := pChild.add qChild
  let pair := two.mul children
  let moment := ((n.mul n).mul n).add (n.mul n)
  let comp := signTableCompressionDirectory hq capacity pBits qBits
  have hMoment : LayerDirectory (fun x => signMergePairMomentFrame (L x) (M x) (route x)) :=
    (LayerDirectory.source (pair.add ha)).routeCarryAlong hm pair hRoute (fun _ _ h => .copy h)
  have hPattern : LayerDirectory (fun x => signMergePairPatternFrame (L x) (M x) (route x)) := by
    apply hMoment.routeCarryAlong P (moment.add pair)
      (signMergePairSlicesDirectory hm.width children pChild)
    intro shape layer wire hShape _ hWire
    let w := moment.comp hShape
    exact .branch (hWire.lt w) (.copy hWire)
      (.copy ((hm.width.comp hShape).add (hWire.sub w)))
  have hQuery : LayerDirectory (fun x => signMergePairQueryFrame (L x) (M x) (route x)) := by
    apply hPattern.routeCarryAlong Q (moment.add P.resultCount)
      (signMergePairSlicesDirectory ((P.width.add moment).add pChild) children qChild)
    intro shape layer wire hShape _ hWire
    let w := moment.comp hShape
    exact .branch (hWire.lt w) (.copy ((P.width.comp hShape).add hWire)) (.copy (hWire.sub w))
  have hCompressed : LayerDirectory (fun x => signMergePairCompressed (L x) (M x) (route x)) := by
    apply hQuery.routeInto comp
    intro shape layer wire hShape _ hWire
    let w := moment.comp hShape
    let mid := (moment.add (n.mul pBits)).comp hShape
    let p := hWire.sub w
    let q := hWire.sub mid
    let base := Q.width.comp hShape
    exact .branch (hWire.lt w) (.copy (base.add hWire))
      (.branch (hWire.lt mid)
        (.branch (p.lt (P.resultCount.comp hShape)) (.copy ((base.add w).add p))
          (DirectoryGate.constant false))
        (.branch (q.lt (Q.resultCount.comp hShape)) (.copy q) (DirectoryGate.constant false)))
  let left := hs.mul pBits
  let right := hs.mul qBits
  unfold signMergePairSchedule
  apply hCompressed.routeInto (LayerDirectory.source (left.add right))
  intro shape layer wire hShape _ hWire
  let bound := left.comp hShape
  exact .branch (hWire.lt bound) (.copy hWire)
    (.copy (((n.mul pBits).comp hShape).add (hWire.sub bound)))

end RelativizedClasses
