import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.MachineTapeBoundaries
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.EmbeddedTapeMachine

/-! # Reusing a local tape-space contract in a larger controller -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- Fill the selected tapes from a smaller frame and retain all untouched physical tapes. -/
noncomputable def MachineTapes.embed {k n : ℕ} (localTapes : MachineTapes k)
    (slots : Fin k ↪ Fin n) (frame : Fin n → Tape) : MachineTapes n := by
  classical
  exact ⟨localTapes.input,
    fun i => if h : i ∈ Set.range slots then localTapes.work (Classical.choose h) else frame i,
    localTapes.output⟩

/-- An embedded register is read at its image index. -/
@[simp] theorem MachineTapes.embed_at {k n : ℕ} (localTapes : MachineTapes k)
    (slots : Fin k ↪ Fin n) (frame : Fin n → Tape) (i : Fin k) :
    (localTapes.embed slots frame).work (slots i) = localTapes.work i := by
  classical
  have inside : slots i ∈ Set.range slots := Set.mem_range_self i
  have eq : Classical.choose inside = i :=
    slots.injective (Classical.choose_spec inside)
  change (if h : slots i ∈ Set.range slots then localTapes.work (Classical.choose h)
    else frame (slots i)) = localTapes.work i
  rw [dite_eq_left inside, eq]

/-- An unused register is preserved by the embedding. -/
theorem MachineTapes.embed_outside {k n : ℕ} (localTapes : MachineTapes k)
    (slots : Fin k ↪ Fin n) (frame : Fin n → Tape) {i : Fin n}
    (outside : i ∉ Set.range slots) : (localTapes.embed slots frame).work i = frame i := by
  classical
  change (if h : i ∈ Set.range slots then localTapes.work (Classical.choose h)
    else frame i) = frame i
  exact dite_eq_right outside

private theorem embedTapes_cfg {k n : ℕ} {machine : TM k} (localTapes : MachineTapes k)
    (slots : Fin k ↪ Fin n) (frame : Fin n → Tape) (state : machine.Q) :
    (localTapes.embed slots frame).atState (Q := (embedWorkTM machine slots).Q) state =
      embedWorkCfg machine slots frame (localTapes.atState state) := rfl

/-- An embedded callback preserves its frame and charges the maximum workspace of either side. -/
theorem WorkspaceBetween.embed {k n inputLength space : ℕ} {machine : TM k}
    {first last : MachineTapes k}
    (run : WorkspaceBetween machine first last inputLength space)
    (slots : Fin k ↪ Fin n) (frame : Fin n → Tape)
    (parked : ∀ i, i ∉ Set.range slots → Parked (frame i))
    (fits : ∀ i, i ∉ Set.range slots → (frame i).head ≤ space) :
    WorkspaceBetween (embedWorkTM machine slots) (first.embed slots frame)
      (last.embed slots frame) inputLength space := by
  obtain ⟨time, trace⟩ := run.2
  constructor
  · rw [WorkspaceBetween] at run
    intro cfg visited

    exact embedWork_keepsWindow slots frame parked fits _ run.1 _ visited
  · refine ⟨time, ?_⟩

    exact embedWork_reachesIn slots frame parked trace

end RelativizedClasses
