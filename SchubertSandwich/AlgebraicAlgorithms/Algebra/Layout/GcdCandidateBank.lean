import SchubertSandwich.AlgebraicAlgorithms.Algebra.Remainder.Candidate
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.BroadcastFamily
import SchubertSandwich.AlgebraicAlgorithms.Algebra.FirstPassingDirectory

/-! # Parallel candidate rows and the first valid common-factor flag -/

namespace RelativizedClasses

open Complexity

/-- Every candidate degree gets the same number of registers and gate layers. -/
abbrev gcdCandidateArms (q size pDegree rDegree : ℕ) : LayerSchedule :=
  broadcastFamily (remainderCandidateSchedule q size pDegree rDegree) (2 ^ q)

/-- Retain the first input's coefficients for the fallback degree. -/
abbrev gcdCandidateBank (q size pDegree rDegree : ℕ) : LayerSchedule :=
  let n := 2 ^ q
  let A := gcdCandidateArms q size pDegree rDegree
  (bitSource (2 * (n * n))).routeInto (A.carryAlong (n * n))
    (A.carryRoute AddressedGate.copy AddressedGate.copy)

/-- The fallback flag is set at the first operand's degree. -/
def gcdCandidateDecisionRoute (q size pDegree rDegree i : ℕ) : AddressedGate :=
  let C := remainderCandidateSchedule q size pDegree rDegree 0
  if i = pDegree then .constant true
  else if i < pDegree ∧ i ≤ rDegree then .copy (i * C.width) else .constant false

/-- The one-hot first passing mask keeps all candidates and the fallback record. -/
abbrev gcdCandidateDecisionFrame (q size pDegree rDegree : ℕ) : LayerSchedule :=
  let B := gcdCandidateBank q size pDegree rDegree
  let S := firstPassingSchedule q
  B.routeInto (S.carryAlong B.resultCount)
    (S.carryRoute (gcdCandidateDecisionRoute q size pDegree rDegree) AddressedGate.copy)

private theorem gcdCandidateArmDirectory {q size pDegree rDegree : List Bool → ℕ}
    (hq : UnaryFn q) (hs : DirectoryNat size) (hp : DirectoryNat pDegree) (hr : DirectoryNat
      rDegree) :
    LayerDirectory (fun x => gcdCandidateArms (q x) (size x) (pDegree x) (rDegree x)) := by
  let C := remainderCandidateDirectory hq hs hp hr (DirectoryNat.constant 0)
  refine broadcastFamilyDirectory
    (family := fun x => remainderCandidateSchedule (q x) (size x) (pDegree x) (rDegree x))
    (DirectoryNat.twoPow hq) C ?_
  intro shape block layer wire hf hb hl hw
  exact (remainderCandidateDirectory (hq.comp hf) (hs.comp hf) (hp.comp hf) (hr.comp hf) hb).router
    id_mem_FP hl hw

/-- The bank retains the input prefix without affecting descriptor work space. -/
theorem gcdCandidateBankDirectory {q size pDegree rDegree : List Bool → ℕ}
    (hq : UnaryFn q) (hs : DirectoryNat size) (hp : DirectoryNat pDegree) (hr : DirectoryNat
      rDegree) :
    LayerDirectory (fun x => gcdCandidateBank (q x) (size x) (pDegree x) (rDegree x)) := by
  let n := DirectoryNat.twoPow hq
  let sq := n.mul n
  let L := (DirectoryNat.constant 2).mul sq
  apply (LayerDirectory.source L).routeCarryAlong (gcdCandidateArmDirectory hq hs hp hr) sq
  · intro shape layer wire hf _ hw
    exact .copy hw
  · intro shape layer wire hf _ hw
    exact .copy hw

/-- Reading the first passing candidate uses the same bounded address arithmetic. -/
theorem gcdCandidateDecisionDirectory {q size pDegree rDegree : List Bool → ℕ}
    (hq : UnaryFn q) (hs : DirectoryNat size) (hp : DirectoryNat pDegree) (hr : DirectoryNat
      rDegree) :
    LayerDirectory (fun x => gcdCandidateDecisionFrame (q x) (size x) (pDegree x) (rDegree x)) := by
  let B := gcdCandidateBankDirectory hq hs hp hr
  let C := remainderCandidateDirectory hq hs hp hr (DirectoryNat.constant 0)
  apply B.routeCarryAlong (firstPassingDirectory hq) B.resultCount
  · intro shape layer wire hf _ hw
    let p := hp.comp hf
    let r := hr.comp hf
    exact .branch (hw.eq p) (DirectoryGate.constant true)
      (.branch ((hw.lt p).and (hw.le r)) (.copy (hw.mul (C.width.comp hf))) (DirectoryGate.constant
        false))
  · intro shape layer wire hf _ hw
    exact .copy hw

end RelativizedClasses
