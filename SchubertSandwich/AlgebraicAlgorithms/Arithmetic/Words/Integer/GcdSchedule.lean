import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Integer.GcdFixedDegrees
import SchubertSandwich.AlgebraicAlgorithms.Algebra.PairDegreeMasks

/-! # Expand the degree pairs and retain the original encoded operands -/

namespace RelativizedClasses

open Complexity

/-- The flattened arm index splits into the two coefficient degrees. -/
abbrev gcdDegreePairArm (q size j : ℕ) : LayerSchedule :=
  integerGcdFixedDegrees q size (j / (2 ^ q)) (j % (2 ^ q))

/-- The candidate grid evaluates every possible pair of coefficient degrees. -/
abbrev gcdDegreePairBank (q size : ℕ) : LayerSchedule :=
  broadcastFamily (gcdDegreePairArm q size) (2 ^ (q + q))

/-- The original polynomial pair is still present beside the candidate outputs. -/
abbrev gcdDegreePairInputFrame (q size : ℕ) : LayerSchedule :=
  let E := gcdDegreePairBank q size
  let count := 2 * (2 ^ q * 2 ^ q)
  (bitSource count).routeInto (E.carryAlong count) (E.carryRoute AddressedGate.copy
    AddressedGate.copy)

/-- Compute the two degree masks beside the already evaluated grid. -/
abbrev gcdDegreePairMaskFrame (q size : ℕ) : LayerSchedule :=
  let E := gcdDegreePairBank q size
  let K := gcdDegreePairInputFrame q size
  let D := pairDegreeMaskSchedule q
  K.routeInto (D.carryAlong E.width)
    (D.carryRoute (fun k => .copy (E.width + k)) AddressedGate.copy)

/-- Each mask condition is the conjunction of the two independent degree flags. -/
def gcdDegreePairMaskGate (q j : ℕ) : AddressedGate :=
  .conj (j / (2 ^ q)) ((parallelDegreeMask q).width + j % (2 ^ q))

/-- Keep the candidate words alongside the flattened one-hot degree-pair mask. -/
abbrev gcdDegreePairJoinedFrame (q size : ℕ) : LayerSchedule :=
  let E := gcdDegreePairBank q size
  let D := pairDegreeMaskSchedule q
  let M := bitSource (2 ^ (q + q))
  (gcdDegreePairMaskFrame q size).routeInto (M.carryAlong E.width)
    (M.carryRoute (gcdDegreePairMaskGate q) (fun k => .copy (D.width + k)))

/-- Only the arm chosen by the degree pair contributes to the returned coefficient array. -/
abbrev integerGcdSchedule (q size : ℕ) : LayerSchedule :=
  let N := 2 ^ (q + q)
  let S := gcdDegreePairJoinedFrame q size
  let C := gcdDegreePairArm q size 0
  S.routeInto (maskedBankSchedule (q + q) (2 ^ q * 2 ^ q))
    (maskedBankGatherRoute (q + q) id (fun j bit => N + (j * C.width + bit)))

/-- Each degree-pair arm's compact program can be queried independently. -/
theorem gcdDegreePairBankDirectory {q size : List Bool → ℕ} (hq : UnaryFn q) (hs : DirectoryNat
    size) :
    LayerDirectory (fun x => gcdDegreePairBank (q x) (size x)) := by
  let twoQ := hq.add hq
  let c := DirectoryNat.constant
  have d : LayerDirectory (fun x => gcdDegreePairArm (q x) (size x) 0) := by
    have z := c 0
    let n := DirectoryNat.twoPow hq
    exact integerGcdFixedDegreesDirectory hq hs (z.div n) (z.mod n)
  refine broadcastFamilyDirectory (family := fun x j => gcdDegreePairArm (q x) (size x) j)
    (DirectoryNat.twoPow twoQ) d ?_
  intro shape slot layer wire hf hj hl hw
  let hQ := hq.comp hf
  let n := DirectoryNat.twoPow hQ
  exact (integerGcdFixedDegreesDirectory hQ (hs.comp hf) (hj.div n) (hj.mod n)).router
    id_mem_FP hl hw

/-- The flat degree-pair mask and coefficient bank have a compact directory. -/
theorem integerGcdDirectory {q size : List Bool → ℕ} (hq : UnaryFn q) (hs : DirectoryNat size) :
    LayerDirectory (fun x => integerGcdSchedule (q x) (size x)) := by
  let n := DirectoryNat.twoPow hq
  let n2 := DirectoryNat.twoPow (hq.add hq)
  let L := (DirectoryNat.constant 2).mul (n.mul n)
  let d := parallelDegreeMaskDirectory hq
  let E := gcdDegreePairBankDirectory hq hs
  let D := pairDegreeMaskDirectory hq
  let c := DirectoryNat.constant 0
  let C := integerGcdFixedDegreesDirectory hq hs (c.div n) (c.mod n)
  have hK : LayerDirectory (fun x => gcdDegreePairInputFrame (q x) (size x)) := by
    apply (LayerDirectory.source L).routeCarryAlong E L
    · intro shape layer wire hf _ hw
      exact .copy hw
    · intro shape layer wire hf _ hw
      exact .copy hw
  have hM : LayerDirectory (fun x => gcdDegreePairMaskFrame (q x) (size x)) := by
    apply hK.routeCarryAlong D E.width
    · intro shape layer wire hf _ hw
      exact .copy ((E.width.comp hf).add hw)
    · intro shape layer wire hf _ hw
      exact .copy hw
  have hJ : LayerDirectory (fun x => gcdDegreePairJoinedFrame (q x) (size x)) := by
    apply hM.routeCarryAlong (LayerDirectory.source n2) E.width
    · intro shape layer wire hf _ hw
      let N := n.comp hf
      exact .conj (hw.div N) ((d.width.comp hf).add (hw.mod N))
    · intro shape layer wire hf _ hw
      exact .copy ((D.width.comp hf).add hw)
  apply maskedBankGatherDirectory hJ (hq.add hq) (n.mul n)
  · intro shape slot hf hj
    exact hj
  · intro shape slot bit hf hj hb
    exact (n2.comp hf).add ((hj.mul (C.width.comp hf)).add hb)

end RelativizedClasses
