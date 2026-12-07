import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.RegisterTransducers
import SchubertSandwich.RelativizedClasses.IndexedReadout.Controller.LiteralLookupMachine
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.EmbeddedTapeBoundaries
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.RunRegisterBounds

/-! # Local descriptor and input-literal replies in the readout controller -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- Execute a descriptor callback independently of its duration on a compact work packet. -/
theorem descriptorReply_run {k n : ℕ} (descriptor : TM k) (slots : Fin (k + 2) ↪ Fin n)
    (nonterminal : descriptor.qstart ≠ descriptor.qhalt)
    (first : MachineTapes n) (packet answer : List Bool) (workspace inputLength capacity : ℕ)
    (writes : TranscribesWithin descriptor packet answer workspace)
    (enough : packet.length + workspace + 2 ≤ capacity) (parked : first.Parked)
    (markers : first.Markers) (fit : first.RegistersFit capacity)
    (headFit : first.input.head ≤ inputLength + 1) (blank : first.output = parkedBlank)
    (ready : ∀ i, first.work (slots i) = descriptor.applyPre packet first.input i) :
    ∃ last, WorkspaceBetween (embedWorkTM descriptor.applyTM slots) first last inputLength
        capacity ∧
      last.input = first.input ∧ last.output = parkedBlank ∧
      (last.work (slots (Fin.last (k + 1)))).HasOutput answer ∧
      ∀ i, i ∉ Set.range slots → last.work i = first.work i := by
  let localFirst := shortCallbackEntry descriptor first.input packet
  have head : max first.input.head 1 ≤ inputLength + (packet.length + workspace + 1) + 1 :=
    max_le (by omega) (by omega)
  obtain ⟨allowed, finish, duration, trace, stop, input, output, result, _⟩ :=
    boundedApply_run descriptor nonterminal writes first.input parked.1 markers.1 inputLength head
  let localLast : MachineTapes (k + 2) := ⟨finish.input, finish.work, finish.output⟩
  have endpoint : finish = localLast.atState descriptor.applyTM.qhalt := Cfg.ext stop rfl rfl rfl
  rw [endpoint] at trace
  have localRun : WorkspaceBetween descriptor.applyTM localFirst localLast inputLength capacity :=
    (show WorkspaceBetween descriptor.applyTM localFirst localLast inputLength
      (packet.length + workspace + 2) from ⟨allowed, duration, trace⟩).mono enough
  have frame := localRun.embed slots first.work (fun i _ => parked.2.1 i)
    (fun i _ => (fit i).1)
  have firstEq : localFirst.embed slots first.work = first := by
    refine MachineTapes.ext_work ?_ ?_ ?_
    · rfl
    · intro i
      by_cases used : i ∈ Set.range slots
      · obtain ⟨j, rfl⟩ := used
        rw [MachineTapes.embed_at]
        exact (ready j).symm
      · exact MachineTapes.embed_outside _ _ _ used
    · exact blank.symm
  rw [firstEq] at frame
  refine ⟨localLast.embed slots first.work, frame, input, output, ?_, ?_⟩
  · rw [MachineTapes.embed_at]
    exact result
  · intro i outside
    exact MachineTapes.embed_outside _ _ _ outside

/-- Execute an addressed read-only input lookup through a selected two-tape block. -/
theorem literalReply_run {n : ℕ} (slots : Fin 2 ↪ Fin n)
    (first : MachineTapes n) (word address : List Bool) (capacity : ℕ)
    (inside : Nat.fromBitsLE address < word.length) (enough : address.length + 2 ≤ capacity)
    (parked : first.Parked) (fit : first.RegistersFit capacity)
    (input : first.input = registerWord word) (blank : first.output = parkedBlank)
    (addr : first.work (slots 0) = registerWord address)
    (result : first.work (slots 1) = parkedBlank) :
    ∃ last, WorkspaceBetween (embedWorkTM literalLookupTM slots) first last word.length capacity ∧
      last.input = first.input ∧ last.output = parkedBlank ∧
      (last.work (slots 1)).HasOutput [word[Nat.fromBitsLE address]] ∧
      ∀ i, i ∉ Set.range slots → last.work i = first.work i := by
  obtain ⟨localLast, localRun, inputSame, outputSame, _, value, _⟩ :=
    literalLookup_run word address inside
  have firstEq : (literalLookupEntry word address).embed slots first.work = first := by
    refine MachineTapes.ext_work ?_ ?_ ?_
    · exact input.symm
    · intro i
      by_cases used : i ∈ Set.range slots
      · obtain ⟨j, rfl⟩ := used
        rw [MachineTapes.embed_at]
        fin_cases j
        · exact addr.symm
        · exact result.symm
      · exact MachineTapes.embed_outside _ _ _ used
    · exact blank.symm
  have embed := (localRun.mono enough).embed slots first.work (fun i _ => parked.2.1 i)
    (fun i _ => (fit i).1)
  rw [firstEq] at embed
  refine ⟨localLast.embed slots first.work, embed, inputSame.trans input.symm, outputSame, ?_, ?_⟩
  · rw [MachineTapes.embed_at]
    exact value
  · intro i outside
    exact MachineTapes.embed_outside _ _ _ outside

end RelativizedClasses
