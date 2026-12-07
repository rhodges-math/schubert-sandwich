import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.Arithmetic.RegisterPhases
import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.LinearLastFlag
import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.Arithmetic.ClockPlacement

/-! # Streaming comparisons for wire and bank coordinates -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- Compare equally wide addresses and retain the comparison history in a separate register. -/
theorem arithmeticCompare_placed {n inputLength capacity : ℕ} (slots : Fin 3 ↪ Fin n)
    (first : MachineTapes n) (ready : RegisterFrameReady first inputLength capacity)
    (left right : List Bool) (lengths : left.length = right.length)
    (storedA : first.work (slots 0) = registerWord left)
    (storedB : first.work (slots 1) = registerWord right)
    (dest : first.work (slots 2) = parkedBlank) (fit : right.length + 2 ≤ capacity) :
    let history := binaryZipScan compareAddressDigit false left right
    let last := first.setWork (slots 2) (registerWord history)
    WorkspaceBetween (embedWorkTM (parkedBinaryScanTM compareAddressDigit false) slots)
      first last inputLength (2 * capacity + 2) ∧
      RegisterFrameReady last inputLength capacity ∧
      history.getLastD false = decide (Nat.fromBitsLE left < Nat.fromBitsLE right) := by
  have run := parkedBinaryScan_between compareAddressDigit false first.input ready.parked.1
    ready.markers.1 inputLength capacity ready.inputHead left right (by rw [lengths]; exact fit) fit
  have placed := arithmeticTriple_placed _ slots first ready (by omega) left right _ storedA storedB
    dest (by rw [binaryZipScan_length]; omega) run.1
  refine ⟨placed.1, placed.2, ?_⟩
  rw [binaryZipScan_compare false left right lengths]
  simp only [Bool.false_eq_true, and_false, or_false]

/-- The last flag of the scan can be extracted without increasing the asymptotic workspace. -/
theorem arithmeticFlagTransform :
    ∃ (op : RegisterTransform (fun word => [word.getLastD false])) (coefficient : ℕ),
      0 < coefficient ∧ ∀ length, op.timeBound.eval length = coefficient * (length + 1) :=
  lastFlag_linearTime.registerTransformTime

end RelativizedClasses
