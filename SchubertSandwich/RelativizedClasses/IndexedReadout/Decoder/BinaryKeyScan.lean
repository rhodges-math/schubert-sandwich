import SchubertSandwich.LinearProgramming.Vectors.Loop
import SchubertSandwich.RelativizedClasses.IndexedReadout.Words.BinaryAddressArithmetic

/-! # A minimum scan on compact binary keys -/

namespace RelativizedClasses

open Complexity Encodings LinearProgramming

/-- Scan the selected keys, retaining the least value and padding the state to a fixed width. -/
def binaryKeyScan (width count : ℕ) (key : ℕ → List Bool) (active : ℕ → Prop)
    [DecidablePred active] (init : List Bool) : List Bool :=
  loopN (fun i acc =>
    if active i ∧ Nat.fromBitsLE (fitTo width (key i)) < Nat.fromBitsLE acc then
      fitTo width (key i) else acc) count (fitTo width init)

/-- A compact selector and compact keys give a polynomial-time minimum scan. -/
theorem binaryKeyScan_mem_FP {Width Count : List Bool → ℕ} {Init : List Bool → List Bool}
    {Key : List Bool → ℕ → List Bool} {Active : List Bool → ℕ → Prop}
    [∀ z, DecidablePred (Active z)]
    (hwidth : UnaryFn Width) (hcount : UnaryFn Count) (hinit : Init ∈ FP)
    (hkey : (fun q => Key (pairFst q) (pairSnd q).length) ∈ FP)
    (hactive : FPPred (fun q => Active (pairFst q) (pairSnd q).length)) :
    (fun z => binaryKeyScan (Width z) (Count z) (Key z) (Active z) (Init z)) ∈ FP := by
  let round z i acc :=
    if Active z i ∧ Nat.fromBitsLE (fitTo (Width z) (Key z i)) < Nat.fromBitsLE acc then
      fitTo (Width z) (Key z i) else acc
  have hz : (fun q => pairFst (pairFst q)) ∈ FP := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have hacc : (fun q => pairSnd (pairFst q)) ∈ FP := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have hmetadata := mem_FP_pair hz pairSnd_mem_FP
  have hkey' : (fun q => Key (pairFst (pairFst q)) (pairSnd q).length) ∈ FP :=
    mem_FP_of_eq (mem_FP_comp hmetadata hkey) fun q => by simp
  have hfit := fitTo_mem_FP (hwidth.comp hz) hkey'
  have hactive' : FPPred (fun q => Active (pairFst (pairFst q)) (pairSnd q).length) :=
    (hactive.comp hmetadata).of_iff fun q => by simp
  exact loopN_mem_FP (step := round) (FPPred.ite_mem_FP (hactive'.and
    (binaryAddressLt_fpPred hfit hacc)) hfit hacc)
    (fitTo_mem_FP hwidth hinit) hcount hwidth
    (fun z i acc haccLen => by unfold round; split <;> simp [haccLen])
    (fun z => length_fitTo _ _)

private theorem fromBitsLE_fitTo_of_le (width : ℕ) (bits : List Bool) (h : bits.length ≤ width) :
    Nat.fromBitsLE (fitTo width bits) = Nat.fromBitsLE bits := by
  have hf : fitTo width bits = bits ++ List.replicate (width - bits.length) false := by
    unfold fitTo
    rw [List.take_append, List.take_of_length_le h, List.take_replicate,
      Nat.min_eq_left (Nat.sub_le width bits.length)]
  rw [hf, ← LinearProgramming.binValLE_eq_fromBitsLE,
    binValLE_append_replicate_false, LinearProgramming.binValLE_eq_fromBitsLE]

/-- When all keys fit, padding the compact state leaves the numerical minimum unchanged. -/
theorem fromBitsLE_binaryKeyScan (width count : ℕ) (key : ℕ → List Bool) (active : ℕ → Prop)
    [DecidablePred active] (init : List Bool) (hi : init.length ≤ width)
    (hkey : ∀ i < count, (key i).length ≤ width) :
    Nat.fromBitsLE (binaryKeyScan width count key active init) =
      loopN (fun i m => if active i then min (Nat.fromBitsLE (key i)) m else m)
        count (Nat.fromBitsLE init) := by
  induction count with
  | zero => exact fromBitsLE_fitTo_of_le _ _ hi
  | succ count ih =>
    unfold binaryKeyScan at *
    rw [loopN_succ, loopN_succ]
    have hc := fromBitsLE_fitTo_of_le width (key count) (hkey count (Nat.lt_succ_self _))
    have hind := ih (fun i h => hkey i (h.trans (Nat.lt_succ_self _)))
    rw [hc, hind]
    by_cases ha : active count
    · simp only [ha, true_and, ite_true]
      split
      · rename_i hlt
        rw [hc, min_eq_left hlt.le]
      · rename_i hlt
        rw [hind, min_eq_right (Nat.le_of_not_gt hlt)]
    · simp [ha, hind]

end RelativizedClasses
