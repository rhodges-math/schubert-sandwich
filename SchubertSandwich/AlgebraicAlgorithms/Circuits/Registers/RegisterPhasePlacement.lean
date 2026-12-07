import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.Layout.RewindRegisters
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.EmbeddedTapeBoundaries

/-! # Placing a finite register phase in its assigned tape slots -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- The slot contents and preserved frame together determine the physical tape state. -/
theorem MachineTapes.embed_eq {k n : ℕ} (localTapes : MachineTapes k) (global : MachineTapes n)
    (slots : Fin k ↪ Fin n) (input : localTapes.input = global.input)
    (output : localTapes.output = global.output)
    (work : ∀ i, localTapes.work i = global.work (slots i)) :
    localTapes.embed slots global.work = global := by
  refine MachineTapes.ext_work input (fun j => ?_) output
  by_cases inside : j ∈ Set.range slots
  · obtain ⟨i, rfl⟩ := inside
    rw [MachineTapes.embed_at, work i]
  · exact MachineTapes.embed_outside _ _ _ inside

/-- Placing a checked local machine retains the enclosing frame's readiness. -/
theorem RegisterFrameReady.embed {k n inputLength capacity : ℕ}
    {localTapes : MachineTapes k} {global : MachineTapes n}
    (localReady : RegisterFrameReady localTapes inputLength capacity)
    (globalReady : RegisterFrameReady global inputLength capacity) (slots : Fin k ↪ Fin n) :
    RegisterFrameReady (localTapes.embed slots global.work) inputLength capacity := by
  refine ⟨⟨localReady.parked.1, fun j => ?_, localReady.parked.2.2⟩,
    ⟨localReady.markers.1, fun j => ?_, localReady.markers.2.2⟩,
    fun j => ?_, localReady.inputHead, localReady.outputBlank⟩
  · by_cases inside : j ∈ Set.range slots
    · obtain ⟨i, rfl⟩ := inside
      rw [MachineTapes.embed_at]
      exact localReady.parked.2.1 i
    · rw [MachineTapes.embed_outside _ _ _ inside]
      exact globalReady.parked.2.1 j
  · by_cases inside : j ∈ Set.range slots
    · obtain ⟨i, rfl⟩ := inside
      rw [MachineTapes.embed_at]
      exact localReady.markers.2.1 i
    · rw [MachineTapes.embed_outside _ _ _ inside]
      exact globalReady.markers.2.1 j
  · by_cases inside : j ∈ Set.range slots
    · obtain ⟨i, rfl⟩ := inside
      rw [MachineTapes.embed_at]
      exact localReady.fits i
    · have fits := globalReady.fits j
      change ((localTapes.embed slots global.work).work j).head ≤ capacity ∧ _
      rw [MachineTapes.embed_outside _ _ _ inside]
      exact fits

/-- Place a local run while certifying the physical tapes outside its assigned slots. -/
theorem WorkspaceBetween.placed {k n inputLength capacity budget : ℕ}
    {machine : TM k} {localFirst localLast : MachineTapes k} {globalFirst : MachineTapes n}
    (run : WorkspaceBetween machine localFirst localLast inputLength budget)
    (ready : RegisterFrameReady globalFirst inputLength capacity)
    (allowance : capacity ≤ budget) (slots : Fin k ↪ Fin n)
    (input : localFirst.input = globalFirst.input) (output : localFirst.output = globalFirst.output)
    (work : ∀ i, localFirst.work i = globalFirst.work (slots i)) :
    WorkspaceBetween (embedWorkTM machine slots) globalFirst
      (localLast.embed slots globalFirst.work) inputLength budget := by
  have h := run.embed slots globalFirst.work
    (fun i _ => ready.parked.2.1 i) (fun i _ => (ready.fits i).1.trans allowance)
  rwa [localFirst.embed_eq globalFirst slots input output work] at h

end RelativizedClasses
