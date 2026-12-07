import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.Layout.FixedRegisterProgram
import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.ParkedBinaryScan
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Binary.ShiftMachine
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Binary.PaddingScan
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Binary.AddressScan

/-! # Placing fixed three-register arithmetic routines -/

namespace RelativizedClasses

open Complexity Complexity.TM LinearProgramming

/-- A routine reads two canonical source words and writes one fresh result word. -/
def arithmeticTripleFrame (input : Tape) (left right result : List Bool) : MachineTapes 3 :=
  ⟨input, fun i => if i = 0 then registerWord left
    else if i = 1 then registerWord right else registerWord result, parkedBlank⟩

/-- Install the fresh result at its assigned slot without changing the rest of the frame. -/
theorem arithmeticTriple_placed {n inputLength capacity budget : ℕ}
    (machine : TM 3) (slots : Fin 3 ↪ Fin n) (first : MachineTapes n)
    (ready : RegisterFrameReady first inputLength capacity) (allowance : capacity ≤ budget)
    (left right result : List Bool)
    (storedA : first.work (slots 0) = registerWord left)
    (storedB : first.work (slots 1) = registerWord right)
    (blank : first.work (slots 2) = parkedBlank)
    (spare : result.length + 1 ≤ capacity)
    (localRun : WorkspaceBetween machine (arithmeticTripleFrame first.input left right [])
      (arithmeticTripleFrame first.input left right result) inputLength budget) :
    let last := first.setWork (slots 2) (registerWord result)
    WorkspaceBetween (embedWorkTM machine slots) first last inputLength budget ∧
      RegisterFrameReady last inputLength capacity := by
  let localLast := arithmeticTripleFrame first.input left right result
  let last := first.setWork (slots 2) (registerWord result)
  have run := localRun.placed ready allowance slots rfl ready.outputBlank.symm (by
    intro i
    fin_cases i
    · exact storedA.symm
    · exact storedB.symm
    · exact blank.symm)
  have same : localLast.embed slots first.work = last := by
    refine MachineTapes.ext_work ?_ ?_ ?_
    · rfl
    · intro i
      by_cases inside : i ∈ Set.range slots
      · obtain ⟨i, rfl⟩ := inside
        rw [MachineTapes.embed_at]
        fin_cases i
        · change registerWord left = last.work (slots 0)
          rw [show last.work (slots 0) = first.work (slots 0) from
            MachineTapes.setWork_elsewhere _ (fun equal => by
              have neq : (0 : Fin 3) ≠ 2 := by decide
              exact neq (slots.injective equal)) _]
          exact storedA.symm
        · change registerWord right = last.work (slots 1)
          rw [show last.work (slots 1) = first.work (slots 1) from
            MachineTapes.setWork_elsewhere _ (fun equal => by
              have neq : (1 : Fin 3) ≠ 2 := by decide
              exact neq (slots.injective equal)) _]
          exact storedB.symm
        · exact (MachineTapes.setWork_at _ _ _).symm
      · rw [MachineTapes.embed_outside _ _ _ inside]
        have different : i ≠ slots 2 := fun eq => inside ⟨2, eq.symm⟩
        exact (MachineTapes.setWork_elsewhere _ different _).symm
    · exact ready.outputBlank.symm
  rw [same] at run
  exact ⟨run, ready.setWord _ result spare⟩

/-- A shift appends the original word after zero digits emitted from the width clock. -/
theorem arithmeticShift_placed {n inputLength capacity : ℕ} (slots : Fin 3 ↪ Fin n)
    (first : MachineTapes n) (ready : RegisterFrameReady first inputLength capacity)
    (word clock : List Bool)
    (source : first.work (slots 0) = registerWord word)
    (lengthClock : first.work (slots 1) = registerWord clock)
    (dest : first.work (slots 2) = parkedBlank)
    (sumFit : clock.length + word.length + 2 ≤ capacity) :
    let result := List.replicate clock.length false ++ word
    let last := first.setWork (slots 2) (registerWord result)
    WorkspaceBetween (embedWorkTM binaryShiftTM slots) first last inputLength
        (4 * capacity + 2) ∧ RegisterFrameReady last inputLength capacity := by
  have run := binaryShift_between first.input word clock inputLength capacity
    ready.parked.1 ready.markers.1 ready.inputHead (by omega) (by omega)
  exact arithmeticTriple_placed _ slots first ready (by omega) word clock _ source lengthClock
    dest (by simp; omega) run.1

end RelativizedClasses
