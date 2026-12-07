import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.BinaryKeyScan
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.BinaryAddressDivision
import SchubertSandwich.Paper.ConditionalDecoder.TargetScoreScans

/-! # Reading the coordinate and gap by compact binary scans -/

namespace Sandwich

open Complexity Encodings LinearProgramming RelativizedClasses

/-- The binary key ranks the score first, then the coordinate. -/
def targetScoreKeyWord (d : ℕ) (start : List Bool) (bins : ℕ → List Bool) (i : ℕ) : List Bool :=
  (d * (Nat.fromBitsLE (bins i) + (i + 1) * Nat.fromBitsLE start) + i).bits

/-- Reading the score key requires only compact multiplication and addition. -/
theorem targetScoreKeyWord_mem_FP {Count : List Bool → ℕ} {Start : List Bool → List Bool}
    {Bins : List Bool → ℕ → List Bool}
    (hcount : UnaryFn Count) (hstart : Start ∈ FP)
    (hbins : (fun q => Bins (pairFst q) (pairSnd q).length) ∈ FP) :
    (fun q => targetScoreKeyWord (Count (pairFst q)) (Start (pairFst q))
      (Bins (pairFst q)) (pairSnd q).length) ∈ FP := by
  have hi : UnaryFn fun q => (pairSnd q).length := UnaryFn.length pairSnd_mem_FP
  have hi1 := bits_mem_FP (hi.add (UnaryFn.const 1))
  have hmul := binaryAddressMul_mem_FP hi1 (mem_FP_comp pairFst_mem_FP hstart)
  have hscore := binaryAddressAdd_mem_FP hbins hmul
  have hproduct := binaryAddressMul_mem_FP (bits_mem_FP (hcount.comp pairFst_mem_FP)) hscore
  refine mem_FP_of_eq (binaryAddressAdd_mem_FP hproduct (bits_mem_FP hi)) fun q => ?_
  simp only [targetScoreKeyWord, Function.comp_apply, Nat.fromBitsLE_bits]

/-- One scan finds the first labelled score. The next finds the least larger labelled score. -/
def targetScoreScanWords (width d : ℕ) (start : List Bool) (bins : ℕ → List Bool) :
    List Bool × List Bool :=
  let key := targetScoreKeyWord d start bins
  let sentinel := List.replicate width true
  let first := binaryKeyScan width d key (fun _ => True) sentinel
  let second := binaryKeyScan width d key
    (fun i => Nat.fromBitsLE first < Nat.fromBitsLE (key i)) sentinel
  let p := Nat.fromBitsLE first
  ( (p % d).bits, (Nat.fromBitsLE second / d - p / d).bits )

/-- The pivot and score gap have a polynomial-time binary reader. -/
theorem targetScoreScanWords_mem_FP {Width Count : List Bool → ℕ} {Start : List Bool → List Bool}
    {Bins : List Bool → ℕ → List Bool}
    (hwidth : UnaryFn Width) (hcount : UnaryFn Count) (hstart : Start ∈ FP)
    (hbins : (fun q => Bins (pairFst q) (pairSnd q).length) ∈ FP) :
    (fun z => pair (targetScoreScanWords (Width z) (Count z) (Start z) (Bins z)).1
      (targetScoreScanWords (Width z) (Count z) (Start z) (Bins z)).2) ∈ FP := by
  let key z := targetScoreKeyWord (Count z) (Start z) (Bins z)
  let sentinel z := List.replicate (Width z) true
  let first z := binaryKeyScan (Width z) (Count z) (key z) (fun _ => True) (sentinel z)
  let second z := binaryKeyScan (Width z) (Count z) (key z)
    (fun i => Nat.fromBitsLE (first z) < Nat.fromBitsLE (key z i)) (sentinel z)
  have hkey := targetScoreKeyWord_mem_FP hcount hstart hbins
  have hfirst : first ∈ FP := binaryKeyScan_mem_FP hwidth hcount
    (hwidth.replicate_mem_FP true) hkey (FPPred.const True)
  have hlarge := binaryAddressLt_fpPred (mem_FP_comp pairFst_mem_FP hfirst) hkey
  have hsecond : second ∈ FP := binaryKeyScan_mem_FP hwidth hcount
    (hwidth.replicate_mem_FP true) hkey hlarge
  have hd := bits_mem_FP hcount
  have hpivot := binaryAddressMod_mem_FP hfirst hd
  have hgap := binaryAddressSub_mem_FP (binaryAddressDiv_mem_FP hsecond hd)
    (binaryAddressDiv_mem_FP hfirst hd)
  refine mem_FP_of_eq (mem_FP_pair hpivot hgap) fun z => ?_
  simp only [targetScoreScanWords, key, sentinel, first, second, Nat.fromBitsLE_bits]

end Sandwich
