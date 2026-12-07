import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Binary.CutMachine
import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.Layout.FixedRegisterProgram

/-! # Installing both slices of a wire address in the enclosing frame -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- The cut preserves the source and clock, and writes the padded low word and remaining suffix. -/
theorem binaryCut_placed {n inputLength capacity : ℕ} (slots : Fin 4 ↪ Fin n)
    (first : MachineTapes n) (ready : RegisterFrameReady first inputLength capacity)
    (word clock : List Bool)
    (stored : first.work (slots 0) = registerWord word)
    (clockHere : first.work (slots 1) = registerWord clock)
    (lowBlank : first.work (slots 2) = parkedBlank)
    (highBlank : first.work (slots 3) = parkedBlank)
    (wordFit : word.length + 2 ≤ capacity) (clockFit : clock.length + 2 ≤ capacity) :
    let low := addressAtWidth clock.length word
    let high := word.drop clock.length
    let last := (first.setWork (slots 2) (registerWord low)).setWork (slots 3) (registerWord high)
    WorkspaceBetween (embedWorkTM binaryCutTM slots) first last inputLength (4 * capacity + 2) ∧
      RegisterFrameReady last inputLength capacity := by
  let low := addressAtWidth clock.length word
  let high := word.drop clock.length
  let localLast := binaryCutFrame first.input word clock low high
  let firstLow := first.setWork (slots 2) (registerWord low)
  let last := firstLow.setWork (slots 3) (registerWord high)
  have lowFit : low.length + 1 ≤ capacity := by
    rw [show low = addressAtWidth clock.length word from rfl, addressAtWidth_eq,
      Nat.length_toBitsLE]
    omega
  have highFit : high.length + 1 ≤ capacity := by
    simp only [high, List.length_drop]
    omega
  have scanned := binaryCut_between first.input word clock inputLength capacity ready.parked.1
    ready.markers.1 ready.inputHead wordFit clockFit
  have run := scanned.1.placed ready (by omega) slots rfl ready.outputBlank.symm (by
    intro i
    fin_cases i
    · exact stored.symm
    · exact clockHere.symm
    · exact lowBlank.symm
    · exact highBlank.symm)
  have preserved (i : Fin n) (avoidLow : i ≠ slots 2) (avoidHigh : i ≠ slots 3) :
      last.work i = first.work i :=
    (MachineTapes.setWork_elsewhere _ avoidHigh _).trans
      (MachineTapes.setWork_elsewhere _ avoidLow _)
  have differs : slots 2 ≠ slots 3 := fun eq => (by decide : (2 : Fin 4) ≠ 3) (slots.injective eq)
  have finishEq : localLast.embed slots first.work = last := by
    refine MachineTapes.ext_work rfl (fun i => ?_) ready.outputBlank.symm
    by_cases inside : i ∈ Set.range slots
    · obtain ⟨j, rfl⟩ := inside
      rw [MachineTapes.embed_at]
      fin_cases j
      · change registerWord word = last.work (slots 0)
        exact ((preserved _ (fun h => (by decide : (0 : Fin 4) ≠ 2) (slots.injective h))
          (fun h => (by decide : (0 : Fin 4) ≠ 3) (slots.injective h))).trans stored).symm
      · change registerWord clock = last.work (slots 1)
        exact ((preserved _ (fun h => (by decide : (1 : Fin 4) ≠ 2) (slots.injective h))
          (fun h => (by decide : (1 : Fin 4) ≠ 3) (slots.injective h))).trans clockHere).symm
      · change registerWord low = last.work (slots 2)
        exact ((MachineTapes.setWork_elsewhere _ differs _).trans
          (MachineTapes.setWork_at _ _ _)).symm
      · exact (MachineTapes.setWork_at _ _ _).symm
    · rw [MachineTapes.embed_outside _ _ _ inside]
      exact (preserved _ (fun eq => inside ⟨2, eq.symm⟩) (fun eq => inside ⟨3, eq.symm⟩)).symm
  rw [finishEq] at run
  exact ⟨run, (ready.setWord (slots 2) low lowFit).setWord (slots 3) high highFit⟩

end RelativizedClasses
