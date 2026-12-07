import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.WindowOutputData

/-! # Run one transcriber and query the oracle at its computed output length -/

namespace RelativizedClasses

open Complexity CircuitIteration

private theorem delimiterFlag_width_pos (time : ℕ) : 0 < (delimiterFlagCircuit time).width := by
  change 0 < dnfWidth (oraclePrefixWidth time) 1
  unfold dnfWidth dnfScratchBase
  omega

/-- The completed tape row is read once. Its delimiter flags designate the corresponding query. -/
noncomputable def transcriberOracleCircuit {k : ℕ} (M : TM k) (arity time : ℕ)
    (fixed : List Bool) : OracleCircuit arity :=
  let width := (fixed.length + arity) + time + 2
  let raw := windowOutputDatumPorts M width arity time (by omega) fixed
  let payload := raw.parallelStep (delimiterFlagCircuit time) (delimiterFlag_width_pos time)
  payload.circuit.splice (oraclePrefixMux time) payload.output

/-- The circuit asks membership of the exact transcribed word, including variable output lengths. -/
theorem transcriberOracleCircuit_spec {k arity : ℕ} {M : TM k}
    {f : List Bool → List Bool} {timeBound : ℕ → ℕ} (hM : M.ComputesInTime f timeBound)
    (fixed : List Bool) (Q : Language) (input : Fin arity → Bool) :
    let time := timeBound (fixed.length + arity)
    (transcriberOracleCircuit M arity time fixed).eval Q input = true ↔
      f (fixed ++ List.ofFn input) ∈ Q := by
  dsimp only
  let source := fixed ++ List.ofFn input
  let time := timeBound (fixed.length + arity)
  let width := (fixed.length + arity) + time + 2
  have hlen : source.length = fixed.length + arity := by simp [source]
  have hw : time + 1 < width := by dsimp [width]; omega
  have run : ∃ cfg, (f source).length ≤ time ∧ cfg.output.HasOutput (f source) ∧
      (windowOrbitInstance M width source).next^[time] (windowOrbitInstance M width source).start =
        windowStateWires M cfg width := by
    have hf := outputTableauOrbit_spec hM source
    dsimp only at hf
    rw [hlen] at hf
    exact hf
  obtain ⟨cfg, hword, hout, hrow⟩ := run
  let raw := windowOutputDatumPorts M width arity time hw fixed
  let filtered := raw.parallelStep (delimiterFlagCircuit time) (delimiterFlag_width_pos time)
  let data (i : Fin (oraclePrefixWidth time)) :=
    windowPortValue M cfg width (windowOutputDatumPort k (Fintype.card M.Q) width time hw i)
  have hraw : raw.value Q input = data :=
    windowOutputDatumPorts_value M width arity time hw fixed Q input hrow
  have hfiltered : filtered.value Q input = (delimiterFlagCircuit time).eval data := by
    rw [OraclePorts.parallelStep_value, hraw]
  let last : Fin (time + 1) := ⟨(f source).length, Nat.lt_succ_of_le hword⟩
  obtain ⟨hmarker, hbefore⟩ := windowOutputDatum_tags M cfg hw hword hout
  have hflags := delimiterFlagCircuit_unique time data last hmarker hbefore
  have hpayload : oraclePrefixPayload time ((delimiterFlagCircuit time).eval data) last
    = f source := by
    refine List.ext_getElem (by simp [oraclePrefixPayload, last]) fun i hi hj => ?_
    unfold oraclePrefixPayload at hi ⊢
    rw [List.getElem_ofFn, delimiterFlagCircuit_value _ _ _ (hj.trans_le hword)]
    exact windowOutputDatum_payload M cfg hw hword hout i hj
  change (filtered.circuit.splice (oraclePrefixMux time) filtered.output).eval Q input = true ↔ _
  rw [OracleCircuit.eval_splice]
  change (oraclePrefixMux time).eval Q (filtered.value Q input) = true ↔ _
  rw [hfiltered, oraclePrefixMux_spec time Q _ last hflags, hpayload]

end RelativizedClasses

