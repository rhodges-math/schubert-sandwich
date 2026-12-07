import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSturm.Directory
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSturm.Core
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ParallelDegreeDirectory

/-! # Tests layer: compact directory of the Sturm core -/

namespace RelativizedClasses

open Complexity

section Directory

variable {q : List Bool → ℕ} (hq : UnaryFn q)
include hq

/-- The numerator stage of a row arm. -/
theorem sturmNumeratorStageDirectory {S A B j : List Bool → ℕ} (hS : DirectoryNat S)
    (hA : DirectoryNat A) (hB : DirectoryNat B) (hj : DirectoryNat j) :
    LayerDirectory (fun x => sturmNumeratorStage (q x) (S x) (A x) (B x) (j x)) := by
  apply (remainderNumeratorDirectory hq hS hA hB hj).extendWith (wordSumDirectory hq)
  intro shape layer wire hs _ hw
  let W := wordSumDirectory hq
  exact wordSumRoute_gate (hq.comp hs) hw (fun hb hi =>
    .branch (hb.lt ((DirectoryNat.twoPow (hq.comp hs)).sub (DirectoryNat.constant 1)))
      (.copy ((hb.mul (W.width.comp hs)).add hi)) (DirectoryGate.constant false))

/-- A row arm. -/
theorem sturmRowArmDirectory {S A B j : List Bool → ℕ} (hS : DirectoryNat S)
    (hA : DirectoryNat A) (hB : DirectoryNat B) (hj : DirectoryNat j) :
    LayerDirectory (fun x => sturmRowArm (q x) (S x) (A x) (B x) (j x)) := by
  let N := sturmNumeratorStageDirectory hq hS hA hB hj
  let Z := balancedDisjunctionDirectory hq
  let W := wordSumDirectory hq
  let R := remainderDeterminantDirectory hq hS hA hB hj (DirectoryNat.constant 0)
  apply (N.parallelPair (remainderDeterminantBankDirectory hq hS hA hB hj)).extendWith
    (Z.replicate (DirectoryNat.constant 3))
  intro shape layer wire hs _ hw
  let n := DirectoryNat.twoPow (hq.comp hs)
  exact blockRoute_gate (Z.width.comp hs) (Z.literalCount.comp hs) hw (fun hblk hi =>
    .branch (hblk.eq (DirectoryNat.constant 0))
      (.copy ((N.resultCount.comp hs).add ((n.mul (R.width.comp hs)).add hi)))
      (.branch (hblk.eq (DirectoryNat.constant 1)) (.copy ((W.width.comp hs).add hi)) (.copy hi)))

/-- Position of a record entry inside a row arm. -/
theorem sturmRowPos_dir {S a b j c : List Bool → ℕ} (hS : DirectoryNat S)
    (ha : DirectoryNat a) (hb : DirectoryNat b) (hj : DirectoryNat j) (hc : DirectoryNat c) :
    DirectoryNat (fun x => sturmRowPos (q x) (S x) (a x) (b x) (j x) (c x)) := by
  let k := DirectoryNat.constant
  let n := DirectoryNat.twoPow hq
  let N := sturmNumeratorStageDirectory hq hS ha hb hj
  let R := remainderDeterminantDirectory hq hS ha hb hj (k 0)
  let W := wordSumDirectory hq
  have cram : ∀ {slot : List Bool → ℕ}, DirectoryNat slot →
      DirectoryNat (fun x => sturmRowCramerAddr (q x) (S x) (a x) (b x) (j x) (slot x)
        (2 ^ q x - 1)) :=
    fun hslot => N.resultCount.add ((hslot.mul R.width).add (n.sub (k 1)))
  exact .branch (hc.eq (k 0)) (k 0)
    (.branch (hc.eq (k 1)) (((k 3).mul n).add (cram n))
      (.branch (hc.eq (k 2)) n
        (.branch (hc.eq (k 3)) ((k 2).mul n)
          (.branch (hc.eq (k 4)) (((k 3).mul n).add (W.width.add (n.sub (k 1))))
            (.branch (hc.eq (k 5)) (((k 3).mul n).add (n.sub (k 1)))
              (((k 3).mul n).add (cram (hc.sub (k 6)))))))))

/-- Position of a head entry inside the head arm. -/
theorem sturmHeadPos_dir {a c : List Bool → ℕ} (ha : DirectoryNat a) (hc : DirectoryNat c) :
    DirectoryNat (fun x => sturmHeadPos (q x) (a x) (c x)) := by
  let k := DirectoryNat.constant
  let n := DirectoryNat.twoPow hq
  let W := wordSumDirectory hq
  exact .branch (hc.eq (k 0)) (k 0)
    (.branch (hc.eq (k 1)) n
      (.branch (hc.eq (k 2)) (((k 2).mul n).add (W.width.add (((k 0).mul n).add (n.sub (k 1)))))
        (.branch (hc.eq (k 3)) (((k 2).mul n).add (n.sub (k 1)))
          (((k 2).mul n).add (W.width.add ((ha.mul n).add (n.sub (k 1))))))))

/-- One Sturm arm. -/
theorem sturmArmDirectory {S a b : List Bool → ℕ} (hS : DirectoryNat S)
    (ha : DirectoryNat a) (hb : DirectoryNat b) :
    LayerDirectory (fun x => sturmArm (q x) (S x) (a x) (b x)) := by
  let R0 := sturmRowArmDirectory hq hS ha hb (DirectoryNat.constant 0)
  have bank : LayerDirectory (fun x => sturmRowBank (q x) (S x) (a x) (b x)) := by
    refine broadcastFamilyDirectory (family := fun x => sturmRowArm (q x) (S x) (a x) (b x))
      (DirectoryNat.twoPow hq) R0 ?_
    intro shape block layer wire hs hblk hl hw
    exact (sturmRowArmDirectory (hq.comp hs) (hS.comp hs) (ha.comp hs) (hb.comp hs) hblk).router
      id_mem_FP hl hw
  apply (bank.parallelPair (sturmHeadArmDirectory hq (ha.sub hb))).routeInto (sturmLogicDirectory
    hq ha hb)
  intro shape layer wire hs _ hw
  let n := DirectoryNat.twoPow (hq.comp hs)
  let len := n.add (DirectoryNat.constant 6)
  exact .copy (.branch (hw.lt (n.mul len))
    (((hw.div len).mul (R0.width.comp hs)).add
      (sturmRowPos_dir (hq.comp hs) (hS.comp hs) (ha.comp hs) (hb.comp hs) (hw.div len)
        (hw.mod len)))
    ((bank.resultCount.comp hs).add (sturmHeadPos_dir (hq.comp hs) (ha.comp hs) (hw.sub
      (n.mul len)))))

/-- The dispatch over the second degree. -/
theorem sturmDispatchDirectory {S m : List Bool → ℕ} (hS : DirectoryNat S) (hm : DirectoryNat m) :
    LayerDirectory (fun x => sturmDispatch (q x) (S x) (m x)) := by
  let n := DirectoryNat.twoPow hq
  let L := (DirectoryNat.constant 2).mul (n.mul n)
  let A0 := sturmArmDirectory hq hS (hm.add (DirectoryNat.constant 0)) (DirectoryNat.constant 0)
  have bank : LayerDirectory (fun x => sturmDispatchBank (q x) (S x) (m x)) := by
    refine broadcastFamilyDirectory (family := fun x => sturmDispatchArm (q x) (S x) (m x))
      n A0 ?_
    intro shape block layer wire hs hblk hl hw
    exact (sturmArmDirectory (hq.comp hs) (hS.comp hs) ((hm.comp hs).add hblk) hblk).router
      id_mem_FP hl hw
  have frameA : LayerDirectory (fun x => sturmDispatchFrameA (q x) (S x) (m x)) := by
    apply (LayerDirectory.source L).extendWith bank
    intro shape layer wire hs _ hw
    exact .copy hw
  have frameB : LayerDirectory (fun x => sturmDispatchFrameB (q x) (S x) (m x)) := by
    apply frameA.extendWith (pairDegreeMaskDirectory hq)
    intro shape layer wire hs _ hw
    exact .copy ((bank.width.comp hs).add hw)
  let P := parallelDegreeMaskDirectory hq
  let D := pairDegreeMaskDirectory hq
  let V := signVariationDirectory hq
  apply maskedBankGatherDirectory frameB hq ((DirectoryNat.constant 2).mul n)
  · intro shape slot hs hslot
    exact (P.width.comp hs).add hslot
  · intro shape slot bit hs hslot hbit
    let n' := DirectoryNat.twoPow (hq.comp hs)
    exact (D.width.comp hs).add ((hslot.mul (A0.width.comp hs)).add
      (((hbit.div n').mul (V.width.comp hs)).add (hbit.mod n')))

/-- **The Sturm core has a compact directory.** -/
theorem sturmCoreDirectory {size : List Bool → ℕ} (hs : DirectoryNat size) :
    LayerDirectory (fun x => sturmCore (q x) (size x)) := by
  let k := DirectoryNat.constant
  let n := DirectoryNat.twoPow hq
  let L := (k 2).mul (n.mul n)
  have hS : DirectoryNat (fun x => 3 * size x + 1) := ((k 3).mul hs).add (k 1)
  apply (LayerDirectory.source L).routeInto (sturmDispatchDirectory hq hS (hs.add (k 1)))
  intro shape layer wire hf _ hw
  let n' := DirectoryNat.twoPow (hq.comp hf)
  let m := (hs.comp hf).add (k 1)
  exact .branch ((hw.lt (n'.mul n')).and (m.le (hw.div n')))
    (.copy ((n'.mul n').add ((((hw.div n').sub m).mul n').add (hw.mod n'))))
    (.copy hw)

end Directory

end RelativizedClasses
