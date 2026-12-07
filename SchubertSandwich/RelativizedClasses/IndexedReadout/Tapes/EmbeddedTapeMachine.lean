import Complexitylib.Models.TuringMachine.Placement.Window
import Complexitylib.Models.TuringMachine.Registers
import Complexitylib.Models.TuringMachine.Combinators.Internal.Generic

/-! # Placing a subroutine on selected work tapes -/

namespace RelativizedClasses

open Complexity Complexity.TM

private noncomputable def workCoordinate {small large : ℕ}
    (chooseTape : Fin small ↪ Fin large) (target : Fin large)
    (inside : target ∈ Set.range chooseTape) : Fin small :=
  Classical.choose inside

private theorem workCoordinate_eq {small large : ℕ}
    (chooseTape : Fin small ↪ Fin large) (target : Fin large)
    (inside : target ∈ Set.range chooseTape) :
    chooseTape (workCoordinate chooseTape target inside) = target :=
  Classical.choose_spec inside

private theorem workCoordinate_image {small large : ℕ}
    (chooseTape : Fin small ↪ Fin large) (index : Fin small)
    (inside : chooseTape index ∈ Set.range chooseTape) :
    workCoordinate chooseTape (chooseTape index) inside = index :=
  chooseTape.injective (workCoordinate_eq chooseTape _ inside)

/-- Run a subroutine on designated work tapes, holding every other parked tape fixed. -/
noncomputable def embedWorkTM {small large : ℕ} (machine : TM small)
    (chooseTape : Fin small ↪ Fin large) : TM large := by
  classical
  exact
    { Q := machine.Q
      qstart := machine.qstart
      qhalt := machine.qhalt
      δ := fun state input work output =>
        let update := machine.δ state input (work ∘ chooseTape) output
        (update.1,
          fun i => if h : i ∈ Set.range chooseTape then
            update.2.1 (workCoordinate chooseTape i h) else readBackWrite (work i),
          update.2.2.1, update.2.2.2.1,
          fun i => if h : i ∈ Set.range chooseTape then
            update.2.2.2.2.1 (workCoordinate chooseTape i h) else idleDir (work i),
          update.2.2.2.2.2)
      δ_right_of_start := by
        intro state input work output
        obtain ⟨inputMarker, workMarker, outputMarker⟩ :=
          machine.δ_right_of_start state input (work ∘ chooseTape) output
        refine ⟨inputMarker, fun i marker => ?_, outputMarker⟩
        dsimp only
        split
        · rename_i inside
          apply workMarker (workCoordinate chooseTape i inside)
          simpa only [Function.comp_apply, workCoordinate_eq] using marker
        · exact idleDir_right_of_start marker }

/-- Embed a local configuration, with the frame supplying all unselected tapes. -/
noncomputable def embedWorkCfg {small large : ℕ} (machine : TM small)
    (chooseTape : Fin small ↪ Fin large) (frame : Fin large → Tape)
    (cfg : Cfg small machine.Q) : Cfg large (embedWorkTM machine chooseTape).Q := by
  classical
  exact ⟨cfg.state, cfg.input,
    fun i => if h : i ∈ Set.range chooseTape then
      cfg.work (workCoordinate chooseTape i h) else frame i,
    cfg.output⟩

/-- At an embedded tape index, the configuration reads the source work tape. -/
@[simp] theorem embedWorkCfg_at {small large : ℕ} {machine : TM small}
    (chooseTape : Fin small ↪ Fin large) (frame : Fin large → Tape)
    (cfg : Cfg small machine.Q) (i : Fin small) :
    (embedWorkCfg machine chooseTape frame cfg).work (chooseTape i) = cfg.work i := by
  classical
  change (if h : chooseTape i ∈ Set.range chooseTape then
    cfg.work (workCoordinate chooseTape (chooseTape i) h) else frame (chooseTape i)) = cfg.work i
  rw [dite_eq_left (Set.mem_range_self i), workCoordinate_image]

/-- Outside the embedding, the configuration retains the ambient work tape. -/
theorem embedWorkCfg_outside {small large : ℕ} {machine : TM small}
    (chooseTape : Fin small ↪ Fin large) (frame : Fin large → Tape)
    (cfg : Cfg small machine.Q) {i : Fin large} (h : i ∉ Set.range chooseTape) :
    (embedWorkCfg machine chooseTape frame cfg).work i = frame i := by
  classical
  change (if p : i ∈ Set.range chooseTape then cfg.work (workCoordinate chooseTape i p)
    else frame i) = frame i
  exact dite_eq_right h

/-- The ordinary transition commutes with placement on the selected tapes. -/
theorem embedWork_step {small large : ℕ} {machine : TM small}
    (chooseTape : Fin small ↪ Fin large) (frame : Fin large → Tape)
    (parked : ∀ i, i ∉ Set.range chooseTape → Parked (frame i))
    (cfg : Cfg small machine.Q) :
    (embedWorkTM machine chooseTape).step (embedWorkCfg machine chooseTape frame cfg) =
      (machine.step cfg).map (embedWorkCfg machine chooseTape frame) := by
  classical
  by_cases stop : cfg.state = machine.qhalt
  · simp [TM.step, embedWorkTM, embedWorkCfg, stop]
    rfl
  · cases hstep : machine.step cfg with
    | none => exact absurd hstep (by simp [TM.step, stop])
    | some after =>
      simp only [TM.step, stop, ite_false, Option.some.injEq] at hstep
      subst hstep
      have heads :
          (fun i : Fin small =>
            ((embedWorkCfg machine chooseTape frame cfg).work (chooseTape i)).read) =
            (fun i => (cfg.work i).read) := by
        funext i
        rw [embedWorkCfg_at]
      simp only [TM.step, Option.map_some,
        show (embedWorkCfg machine chooseTape frame cfg).state = cfg.state from rfl,
        show (embedWorkTM machine chooseTape).qhalt = machine.qhalt from rfl]
      change ((fun i => ((embedWorkCfg machine chooseTape frame cfg).work i).read) ∘ chooseTape) =
        _ at heads
      dsimp only [embedWorkTM]
      simp only [stop, ite_false]
      rw [show (embedWorkCfg machine chooseTape frame cfg).input = cfg.input from rfl,
        show (embedWorkCfg machine chooseTape frame cfg).output = cfg.output from rfl, heads]
      refine congrArg some (Cfg.mk.injEq _ _ _ _ _ _ _ _ |>.mpr ⟨rfl, rfl, ?_, rfl⟩)
      funext i
      by_cases inside : i ∈ Set.range chooseTape
      · obtain ⟨j, rfl⟩ := inside
        simp only [dite_eq_left (Set.mem_range_self j), workCoordinate_image, embedWorkCfg_at]
      · simp only [dite_eq_right inside, embedWorkCfg_outside chooseTape frame _ inside]
        exact Tape.writeAndMove_readBack_idle_of_ne_start _ (parked i inside).read_ne_start

/-- An exact timed local run lifts to the larger machine without touching its parked frame. -/
theorem embedWork_reachesIn {small large : ℕ} {machine : TM small}
    (chooseTape : Fin small ↪ Fin large) (frame : Fin large → Tape)
    (parked : ∀ i, i ∉ Set.range chooseTape → Parked (frame i)) {time : ℕ}
    {first last : Cfg small machine.Q} (run : machine.reachesIn time first last) :
    (embedWorkTM machine chooseTape).reachesIn time (embedWorkCfg machine chooseTape frame first)
      (embedWorkCfg machine chooseTape frame last) := by
  apply reachesIn_map' _ _ run
  intro before after step
  rw [embedWork_step chooseTape frame parked before, step, Option.map_some]

/-- The workspace of an embedded subroutine is bounded by its local window and its frame. -/
theorem embedWork_keepsWindow {small large inputLength space : ℕ} {machine : TM small}
    (chooseTape : Fin small ↪ Fin large) (frame : Fin large → Tape)
    (parked : ∀ i, i ∉ Set.range chooseTape → Parked (frame i))
    (bounded : ∀ i, i ∉ Set.range chooseTape → (frame i).head ≤ space)
    (entry : Cfg small machine.Q)
    (localWindow : ∀ cfg, machine.reaches entry cfg → cfg.WithinDecisionSpace inputLength space) :
    ∀ cfg, (embedWorkTM machine chooseTape).reaches (embedWorkCfg machine chooseTape frame entry)
        cfg → cfg.WithinDecisionSpace inputLength space := by
  intro cfg reached
  obtain ⟨smallCfg, run, rfl⟩ := reaches_map_reflect _ (embedWork_step chooseTape frame parked)
    entry cfg reached
  obtain ⟨⟨work, input⟩, output⟩ := localWindow smallCfg run
  refine ⟨⟨fun i => ?_, input⟩, output⟩
  by_cases inside : i ∈ Set.range chooseTape
  · obtain ⟨j, rfl⟩ := inside
    rw [embedWorkCfg_at]
    exact work j
  · rw [embedWorkCfg_outside chooseTape frame _ inside]
    exact bounded i inside

end RelativizedClasses
