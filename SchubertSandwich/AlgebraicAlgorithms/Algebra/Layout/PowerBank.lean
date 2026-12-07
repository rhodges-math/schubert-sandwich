import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.PowerCorrect
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ParallelScheduleFamily
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ScheduleRouting

/-! # Simultaneous modular powers of one input word -/

namespace RelativizedClasses

/-- Each successive block computes one exponent of the same input. -/
abbrev powerBankFamily (q : ℕ) : LayerSchedule :=
  parallelScheduleFamily (fun j => powerSchedule q j q) (2 ^ q)
    (powerSchedule q 0 q).width (powerSchedule q 0 q).depth

/-- Copy the input into all the power blocks. -/
def powerBankInputGate (q wire : ℕ) : AddressedGate :=
  let k := wire % (powerSchedule q 0 q).width
  if k < 2 ^ q then .copy k else .constant false

/-- The input word is broadcast, and all fitting exponents are computed in one round bank. -/
abbrev powerBank (q : ℕ) : LayerSchedule :=
  (bitSource (2 ^ q)).routeInto (powerBankFamily q) (powerBankInputGate q)

/-- The block indexed by j returns the jth power of the input word. -/
theorem powerBank_contents {q : ℕ} (x : ZMod (2 ^ (2 ^ q))) (j i : Fin (2 ^ q)) :
    (powerBank q).contents (modularBit x) (powerBank q).depth
      (j.val * (powerSchedule q 0 q).width + i.val) = modularBit (x ^ j.val) i := by
  let n := 2 ^ q
  let S := powerSchedule q 0 q
  let B := powerBankFamily q
  let args := fun _ : Fin n => modularBit x
  let next := fun k : Fin B.literalCount =>
    (powerBankInputGate q k.val).eval ((bitSource n).contents (modularBit x) 0)
  have hp : next = parallelScheduleInputs (family := fun j => powerSchedule q j q)
      (width := S.width) args := by
    funext k
    change (powerBankInputGate q k.val).eval ((bitSource n).contents (modularBit x) 0) =
      (powerSchedule q (k.val / S.width) q).contents (modularBit x) 0 (k.val % S.width)
    change (if k.val % S.width < n then .copy (k.val % S.width) else .constant false :
      AddressedGate).eval ((bitSource n).contents (modularBit x) 0) = _
    by_cases hk : k.val % S.width < n
    · rw [ite_eq_left hk, AddressedGate.eval]
      rfl
    · rw [ite_eq_right hk, AddressedGate.eval, LayerSchedule.contents, dite_eq_right hk]
  rw [LayerSchedule.routeInto_contents]
  change B.contents next B.depth (j.val * S.width + i.val) = _
  rw [hp]
  let bit : Fin S.width := ⟨i.val, i.isLt.trans_le S.resultCount_le⟩
  change B.contents _ B.depth (j.val * S.width + bit.val) = _
  have hrun := parallelScheduleFamily_contents (family := fun j => powerSchedule q j q)
    (depth := S.depth) (fun _ => rfl) (fun _ => rfl) args B.depth j bit
  exact hrun.trans (((powerSchedule q j.val q).eval_eq_contents (modularBit x) i).symm.trans
    (powerSchedule_eval j.isLt x i))

end RelativizedClasses
