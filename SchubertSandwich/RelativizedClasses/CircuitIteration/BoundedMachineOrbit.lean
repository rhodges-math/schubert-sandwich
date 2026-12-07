import SchubertSandwich.RelativizedClasses.CircuitIteration.TransitionOutputs
import SchubertSandwich.RelativizedClasses.CircuitIteration.OrbitEncoding
import SchubertSandwich.RelativizedClasses.CircuitIteration.Membership

/-! # The bounded Turing transition as a circuit orbit -/

namespace RelativizedClasses.CircuitIteration

open Complexity Function

/-- Match the candidate row before supplying its successor bit. -/
noncomputable def windowLiteral {k : ℕ} (M : TM k) (width p row slot : ℕ) : InputBit :=
  if slot < guardLength k then guardLiteral M width row slot
  else outputLiteral M width p row (slot - guardLength k)

/-- The bounded deterministic Turing successor is a simultaneous circuit. -/
noncomputable def windowCircuit {k : ℕ} (M : TM k) (width : ℕ) : ParallelBitCircuit :=
  dnfCircuit (windowStateWidth k (Fintype.card M.Q) width) (candidateCount M width)
    (guardLength k + 2) (windowLiteral M width)

/-- Run the bounded successor on the initial configuration, with verdict at the first bit. -/
noncomputable def windowOrbitInstance {k : ℕ} (M : TM k) (width : ℕ)
    (input : List Bool) : OrbitInstance :=
  dnfOrbitInstance (windowStateWidth k (Fintype.card M.Q) width) (candidateCount M width)
    (guardLength k + 2) (windowLiteral M width)
    (windowStateWires M (M.initCfg input) width) ((windowPortEquiv k
      (Fintype.card M.Q) width) (.inl 0))

/-- The circuit advances the encoded Turing configuration whenever its current heads fit. -/
theorem windowCircuit_eval {k width : ℕ} (M : TM k) (cfg : Cfg k M.Q)
    (hw : 1 < width) (hf : FitsTableauWindow cfg width)
    (p : Fin (windowStateWidth k (Fintype.card M.Q) width)) :
    (windowCircuit M width).eval (windowStateWires M cfg width) p =
      windowStateWires M (windowAdvance M cfg) width p := by
  apply Bool.eq_iff_iff.mpr
  change (dnfCircuit (windowStateWidth k (Fintype.card M.Q) width) (candidateCount M width)
    (guardLength k + 2) (windowLiteral M width)).eval (windowStateWires M cfg width) p = true ↔ _
  rw [dnfCircuit_eval, List.any_eq_true]
  simp only [List.mem_range, List.all_eq_true]
  let input := windowStateWires M cfg width
  constructor
  · rintro ⟨r, _, accepted⟩
    have hg : ∀ s < guardLength k, (guardLiteral M width r s).eval input = true := by
      intro s hs
      have h := accepted s (by omega)
      rw [windowLiteral, ite_eq_left hs] at h
      exact h
    have hm := (candidateMatches_iff M cfg (width := width) (row := r) (by omega)).mp hg
    have hresult := eval_outputLiteral_pair M cfg hw hm p
    have ha (i : ℕ) (hi : i < 2) : (outputLiteral M width p.val r i).eval input = true := by
      have h := accepted (guardLength k + i) (by omega)
      rwa [windowLiteral, ite_eq_right (by omega), Nat.add_sub_cancel_left] at h
    rw [ha 0 (by decide), ha 1 (by decide)] at hresult
    exact hresult.symm
  · intro h
    obtain ⟨r, hr, hread, hheads⟩ := candidate_exists M width (by omega)
      (configurationRead cfg) (fun t => ⟨(finiteTapeOf cfg t).head, finiteTapeOf_head_lt hf t⟩)
    have hm : CandidateMatches M width r cfg := ⟨hread, hheads⟩
    have hgc := (candidateMatches_iff M cfg (width := width) (row := r) (by omega)).mpr hm
    have hout := eval_outputLiteral_pair M cfg hw hm p
    rw [h] at hout
    obtain ⟨h0, h1⟩ := Bool.and_eq_true_iff.mp hout
    refine ⟨r, hr, fun s hs => ?_⟩
    by_cases hlt : s < guardLength k
    · exact (by simpa only [windowLiteral, ite_eq_left hlt] using hgc s hlt)
    · rw [windowLiteral, ite_eq_right hlt]
      rcases (show s - guardLength k = 0 ∨ s - guardLength k = 1 by omega) with hzero | hone
      · rw [hzero]
        exact h0
      · rw [hone]
        exact h1

/-- Every iterate of a bounded orbit encodes the corresponding Turing configuration. -/
theorem windowOrbit_iterates {k width : ℕ} (M : TM k) (input : List Bool)
    (hw : 1 < width)
    (hf : ∀ cfg, M.reaches (M.initCfg input) cfg → FitsTableauWindow cfg width) (j : ℕ) :
    let ins := windowOrbitInstance M width input
    ins.next^[j] ins.start = windowStateWires M (M.runCfg (M.initCfg input) j) width := by
  let ins := windowOrbitInstance M width input
  change ins.next^[j] ins.start = _
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    let current := M.runCfg (M.initCfg input) j
    have hr : M.reaches (M.initCfg input) current := by
      obtain ⟨_, _, run⟩ := M.runCfg_reachesIn (M.initCfg input) j
      exact TM.reaches_of_reachesIn run
    funext i
    change (windowCircuit M width).eval (windowStateWires M current width) i =
      windowStateWires M (windowAdvance M current) width i
    exact windowCircuit_eval M current hw (hf current hr) i

/-- With a window covering the full run, the orbit accepts exactly when the machine does. -/
theorem windowOrbit_accepts {k width : ℕ} (M : TM k) (input : List Bool) (hw : 1 < width)
    (hf : ∀ cfg, M.reaches (M.initCfg input) cfg → FitsTableauWindow cfg width) :
    (windowOrbitInstance M width input).Accepts ↔
      ∃ cfg, M.reaches (M.initCfg input) cfg ∧ M.halted cfg ∧ cfg.output.cells 1 = Γ.one := by
  let ins := windowOrbitInstance M width input
  constructor
  · rintro ⟨j, h⟩
    let c := M.runCfg (M.initCfg input) j
    obtain ⟨_, _, run⟩ := M.runCfg_reachesIn (M.initCfg input) j
    change ins.test (ins.next^[j] ins.start) = true at h
    rw [windowOrbit_iterates M input hw hf j] at h
    change windowStateWires M c width
      ((windowPortEquiv k (Fintype.card M.Q) width) (.inl 0)) = true at h
    rw [windowStateWires_at_verdict, decide_eq_true_eq] at h
    exact ⟨c, TM.reaches_of_reachesIn run, h.1, h.2⟩
  · rintro ⟨c, hreach, hhalt, hv⟩
    obtain ⟨j, hrun⟩ := M.reaches_to_reachesIn hreach
    refine ⟨j, ?_⟩
    change ins.test (ins.next^[j] ins.start) = true
    rw [windowOrbit_iterates M input hw hf j, M.runCfg_eq_of_reachesIn_halted hrun hhalt le_rfl]
    change windowStateWires M c width
      ((windowPortEquiv k (Fintype.card M.Q) width) (.inl 0)) = true
    rw [windowStateWires_at_verdict, decide_eq_true_eq]
    exact ⟨hhalt, hv⟩

/-- The explicit unary-width work tape request is encoded as one dense orbit query. -/
noncomputable def windowOrbitCode {k : ℕ} (M : TM k) (width : ℕ)
    (input : List Bool) : List Bool :=
  encodedDnfOrbit (windowStateWidth k (Fintype.card M.Q) width) (candidateCount M width)
    (guardLength k + 2) (windowLiteral M width) (windowStateBits M (M.initCfg input) width) 0

/-- The word generated by the width-and-input writer is the canonical orbit instance. -/
theorem windowOrbitCode_code {k : ℕ} (M : TM k) (width : ℕ) (input : List Bool) :
    windowOrbitCode M width input = (windowOrbitInstance M width input).code := by
  let n := windowStateWidth k (Fintype.card M.Q) width
  let rows := candidateCount M width
  let slots := guardLength k + 2
  let start := windowStateWires M (M.initCfg input) width
  let accept := (windowPortEquiv k (Fintype.card M.Q) width) (.inl 0)
  have hz : accept.val = 0 := rfl
  change encodedDnfOrbit n rows slots (windowLiteral M width) (List.ofFn start) 0 =
    (dnfOrbitInstance n rows slots (windowLiteral M width) start accept).code
  rw [← hz]
  exact encodedDnfOrbit_code n rows slots (windowLiteral M width) start accept

end RelativizedClasses.CircuitIteration
