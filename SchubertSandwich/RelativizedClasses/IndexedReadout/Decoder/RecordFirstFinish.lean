import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.RecordWordExecution

/-! # Reaching the first terminal update of a packed record machine -/

namespace RelativizedClasses

open Complexity CircuitIteration Function

variable {Frame : Type} {controller : RecordController Frame}

/-- Repeated rounds preserve a terminal Boolean verdict. -/
theorem RecordController.finished_iterate (bit : Bool) (time : ℕ) :
    controller.advance^[time] (RecordStack.finished bit) = RecordStack.finished bit := by
  induction time with
  | zero => rfl
  | succ time ih =>
    rw [Function.iterate_succ_apply', ih]
    rfl

/-- The first terminal stack agrees with the value of a complete local evaluation. -/
theorem RecordEvaluates.firstFinish {frame : Frame} {bit : Bool}
    (result : RecordEvaluates controller frame bit) :
    ∃ last, controller.advance^[last] (.running frame []) = .finished bit ∧
      ∀ i < last, ∀ b, controller.advance^[i] (.running frame []) ≠ .finished b := by
  classical
  obtain ⟨time, ht⟩ := result.run []
  let hits (i : ℕ) := ∃ b, controller.advance^[i] (RecordStack.running frame []) = .finished b
  have hx : ∃ i, hits i := ⟨time, bit, ht⟩
  let last := Nat.find hx
  have hle : last ≤ time := Nat.find_min' hx ⟨bit, ht⟩
  obtain ⟨b, hlast⟩ := Nat.find_spec hx
  have he : controller.advance^[time] (RecordStack.running frame []) = .finished b := by
    change controller.advance^[last] (RecordStack.running frame []) = .finished b at hlast
    rw [← Nat.sub_add_cancel hle, Function.iterate_add_apply, hlast,
      RecordController.finished_iterate]
  have hb : b = bit := RecordStack.finished.inj (he.symm.trans ht)
  subst b
  exact ⟨last, hlast, fun i hi b h => Nat.find_min hx hi ⟨b, h⟩⟩

end RelativizedClasses
