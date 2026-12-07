import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.NormalizedPair.Core
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Integer.DegreeMask

/-! # Append the raw and normalized degree words to a split numerator and denominator -/

namespace RelativizedClasses

open Complexity

/-- The signed normalization supplies this numerator and denominator prefix. -/
abbrev neffNormalizedCoordinateBody (q : ℕ) : ℕ := let n := 2 ^ q; n * n + n

/-- Both degrees have one full modular word in the normalized coordinate record. -/
abbrev neffNormalizedCoordinatePayload (q : ℕ) : ℕ := let n := 2 ^ q; n * n + 3 * n

/-- Copy the body, append the selected raw degree, and zero extend the recovered factor degree. -/
def neffNormalizedTagRoute (q rawDegree coreWidth wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  let body := neffNormalizedCoordinateBody q
  if wire < body then .copy (coreWidth + wire)
  else if wire < body + n then .constant (rawDegree.testBit (wire - body))
  else if wire - (body + n) < q then .copy (wire - (body + n)) else .constant false

/-- Scan the normalized numerator while keeping the complete coordinate body. -/
def neffNormalizedCoordinateTags (source : LayerSchedule) (q rawDegree : ℕ) : LayerSchedule :=
  let G := parallelDegreeSchedule q
  let S := source.routeInto (G.carryAlong (neffNormalizedCoordinateBody q)) (G.carryRoute
    .copy .copy)
  S.routeInto (bitSource (neffNormalizedCoordinatePayload q)) (neffNormalizedTagRoute q
    rawDegree G.width)

/-- Both tags and every copy address are computed on the compact directory. -/
theorem neffNormalizedCoordinateTags_directory {source : List Bool → LayerSchedule}
    (hs : LayerDirectory source) {q rawDegree : List Bool → ℕ}
    (hq : UnaryFn q) (hd : DirectoryNat rawDegree) :
    LayerDirectory (fun x => neffNormalizedCoordinateTags (source x) (q x) (rawDegree x)) := by
  let n := DirectoryNat.twoPow hq
  let w := n.mul n
  let body := w.add n
  let payload := w.add ((DirectoryNat.constant 3).mul n)
  let G := parallelDegreeDirectory hq
  have hS := hs.routeCarryAlong G body (core := fun _ => .copy) (hold := fun _ => .copy)
    (fun _ _ h => .copy h) (fun _ _ h => .copy h)
  unfold neffNormalizedCoordinateTags
  apply hS.routeInto (LayerDirectory.source payload)
  intro shape layer wire hShape _ hWire
  let b := body.comp hShape
  let second := b.add (n.comp hShape)
  let index := hWire.sub second
  let read := (hd.comp hShape).testBit (hWire.sub b)
  exact .branch (hWire.lt b) (.copy ((G.width.comp hShape).add hWire))
    (.branch (hWire.lt second) (.literal read)
      (.branch (index.lt (DirectoryNat.ofUnary (hq.comp hShape))) (.copy index) (.constant false)))

private theorem normalizedDegreeScan_depth (q : ℕ) : (parallelDegreeSchedule q).depth
    = 3 * q + 7 := by
  change q + (1 + (((0 + (1 + ((0 + (1 + q)) + 2))) + (1 + q)) + (1 + 0))) = _
  omega

/-- Two routing layers and the numerator scan account for the tag frame's exact clock. -/
theorem neffNormalizedCoordinateTags_dimensions (source : LayerSchedule) (q rawDegree : ℕ) :
    let S := neffNormalizedCoordinateTags source q rawDegree
    S.literalCount = source.literalCount ∧ S.resultCount = neffNormalizedCoordinatePayload q ∧
      S.depth = source.depth + 3 * q + 9 := by
  intro S
  refine ⟨rfl, rfl, ?_⟩
  change source.depth + (1 + (parallelDegreeSchedule q).depth) + (1 + 0) = _
  rw [normalizedDegreeScan_depth]
  omega

/-- The tags add a short unary clock to the normalizer. -/
theorem neffNormalizedCoordinateTags_depth_unary {source : List Bool → LayerSchedule}
    (hs : UnaryFn (fun x => (source x).depth)) {q : List Bool → ℕ} (hq : UnaryFn q)
    (rawDegree : List Bool → ℕ) :
    UnaryFn (fun x => (neffNormalizedCoordinateTags (source x) (q x) (rawDegree x)).depth) :=
  ((hs.add ((UnaryFn.const 3).mul hq)).add (.const 9)).of_eq (fun x =>
    (neffNormalizedCoordinateTags_dimensions (source x) (q x) (rawDegree x)).2.2.symm)

end RelativizedClasses
