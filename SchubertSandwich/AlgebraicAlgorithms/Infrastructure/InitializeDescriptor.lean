import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.ParsedFields
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.RegisterPhasePlacement

/-! # Starting a directory transcriber on its original read-only request -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- Park the original request, then install its parsed fields in their assigned registers. -/
noncomputable def initializeDirectoryTM {n : ℕ} (slots : Fin 4 ↪ Fin n) : TM n :=
  seqTM skipTM (embedWorkTM directoryParsedFieldsTM slots)

/-- The boot leaves exactly the four parsed words and a blank auxiliary frame. -/
theorem initializeDirectory_between {n : ℕ} (slots : Fin 4 ↪ Fin n)
    (shape : List Bool) (query : Option (List Bool × List Bool)) :
    let packet := pair shape (directoryQueryWord query)
    let start := initialMachineTapes n packet
    let fields : MachineTapes 4 :=
      ⟨registerWord packet, fun i => registerWord (directoryFields shape query i), parkedBlank⟩
    let finish := fields.embed slots (fun _ => parkedBlank)
    WorkspaceBetween (initializeDirectoryTM slots) start finish packet.length (32 *
      (packet.length + 1)) ∧
      RegisterFrameReady finish packet.length (32 * (packet.length + 1)) := by
  let packet := pair shape (directoryQueryWord query)
  let start := initialMachineTapes n packet
  let middle := parkedMachineTapes n packet
  let cap := 32 * (packet.length + 1)
  let fields : MachineTapes 4 :=
    ⟨registerWord packet, fun i => registerWord (directoryFields shape query i), parkedBlank⟩
  let finish := fields.embed slots (fun _ => parkedBlank)
  have positive : 1 ≤ cap := by unfold cap; omega
  have initial := parkInitialMachineTapes_run n packet
  have ready : RegisterFrameReady middle packet.length cap := by
    refine ⟨⟨registerWord_parked _, fun _ => parked_parkedBlank, parked_parkedBlank⟩,
      ⟨registerWord_invariant _, fun _ => startInvariant_initNil.move .right,
        startInvariant_initNil.move .right⟩,
      fun _ => ⟨by change 1 ≤ cap; exact positive, fun j beyond => ?_⟩,
      by change 1 ≤ packet.length + 1; omega, rfl⟩
    exact registerWord_blank_after (word := []) j (by change 0 < j; omega)
  obtain ⟨parsed, settled⟩ := directoryParsedFields_between shape query
  have run : WorkspaceBetween (embedWorkTM directoryParsedFieldsTM slots) middle finish
        packet.length cap :=
    parsed.placed ready le_rfl slots rfl rfl (fun _ => rfl)
  exact ⟨(initial.mono positive).seq_parked positive
    ((initialMachineTapes_markers n packet).cfg _) ready.parked run, settled.embed ready slots⟩

end RelativizedClasses
