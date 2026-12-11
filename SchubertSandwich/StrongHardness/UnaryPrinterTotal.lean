import SchubertSandwich.StrongHardness.HardnessHypothesis
import Complexitylib.Models.TuringMachine.Combinators.Internal.SentinelStep
import Complexitylib.Models.TuringMachine.OutputBounds

/-! # Running a unary printer on inputs of the same length

The input tape is read-only. Interpreting either Boolean symbol as a one
gives the same run as a unary string, without copying or extending that
tape. The work and output tape contents and the running time are preserved.
-/

namespace StrongHardness

open Complexity

private def unarySymbol : Γ → Γ
  | .zero => .one
  | letter => letter

/-- The machine treats all input digits as unary ones. -/
def readUnary {k : ℕ} (M : TM k) : TM k :=
  { M with
    δ := fun q i w o => M.δ q (unarySymbol i) w o
    δ_right_of_start := by
      intro q i w o
      obtain ⟨hi, hw, ho⟩ := M.δ_right_of_start q (unarySymbol i) w o
      exact ⟨fun h => hi (by subst i; rfl), hw, ho⟩ }

private theorem unarySymbol_init (x : List Bool) (i : ℕ) :
    unarySymbol ((Tape.init (x.map Γ.ofBool)).cells i) =
      (Tape.init ((List.replicate x.length true).map Γ.ofBool)).cells i := by
  cases i with
  | zero => rfl
  | succ i =>
    by_cases hi : i < x.length
    · have hi' : i < (List.replicate x.length true).length := by
        simpa only [List.length_replicate] using hi
      rw [Tape.init_ofBool_cells_lt _ _ hi, Tape.init_ofBool_cells_lt _ _ hi',
        List.getElem_replicate]
      cases x[i] <;> rfl
    · have hi' : (List.replicate x.length true).length ≤ i := by
        simpa only [List.length_replicate] using Nat.le_of_not_gt hi
      rw [Tape.init_ofBool_cells_ge _ _ (Nat.le_of_not_gt hi), Tape.init_ofBool_cells_ge _ _ hi']
      rfl

private def realInputCfg {k : ℕ} (M : TM k) (x : List Bool) (c : Cfg k M.Q) :
    Cfg k (readUnary M).Q :=
  { c with input := { (Tape.init (x.map Γ.ofBool)) with head := c.input.head } }

private theorem readUnary_step {k : ℕ} (M : TM k) (x : List Bool) {c d : Cfg k M.Q}
    (hinput : c.input.cells = (Tape.init ((List.replicate x.length true).map Γ.ofBool)).cells)
    (h : M.step c = some d) :
    (readUnary M).step (realInputCfg M x c) = some (realInputCfg M x d) := by
  have hh := TM.state_ne_qhalt_of_step h
  have hread : unarySymbol (realInputCfg M x c).input.read = c.input.read := by
    change unarySymbol ((Tape.init (x.map Γ.ofBool)).cells c.input.head) =
      c.input.cells c.input.head
    rw [unarySymbol_init, hinput]
  simp only [TM.step, hh, ↓reduceIte, Option.some.injEq] at h
  rw [← h]
  simp only [TM.step, realInputCfg, readUnary, hh, ↓reduceIte]
  simp only [realInputCfg] at hread
  rw [hread]
  cases (M.δ c.state c.input.read (fun i => (c.work i).read) c.output.read).2.2.2.1 <;> rfl

private theorem readUnary_reachesIn {k : ℕ} (M : TM k) (x : List Bool)
    {c d : Cfg k M.Q} {steps : ℕ}
    (h : M.reachesIn steps c d)
    (hinput : c.input.cells = (Tape.init ((List.replicate x.length true).map Γ.ofBool)).cells) :
    (readUnary M).reachesIn steps (realInputCfg M x c) (realInputCfg M x d) := by
  induction h with
  | zero => exact .zero
  | step hstep _ ih =>
    exact .step (readUnary_step M x hinput hstep) (ih ((TM.step_input_cells M hstep).trans hinput))

/-- Every printer on unary inputs has a total representative with the same time bound. -/
theorem UnaryPrinter.exists_total {word : ℕ → List Bool} {time : ℕ → ℕ}
    (h : UnaryPrinter word time) :
    ∃ (k : ℕ) (M : TM k) (C : ℕ), 0 < C ∧
      M.ComputesInTime (fun x => word x.length) (fun n => C * (time n + 1)) := by
  obtain ⟨k, M, C, hC, hp⟩ := h
  refine ⟨k, readUnary M, C, hC, fun x => ?_⟩
  obtain ⟨steps, hs, c, hrun, hhalt, hout⟩ := hp x.length
  exact ⟨realInputCfg M x c, steps, hs, readUnary_reachesIn M x hrun rfl, hhalt, hout⟩

end StrongHardness
