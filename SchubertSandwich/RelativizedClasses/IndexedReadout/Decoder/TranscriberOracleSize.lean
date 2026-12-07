import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.TranscriberOracleCircuit
import Mathlib.Algebra.Polynomial.Eval.Defs
import Complexitylib.Classes.P.NormalForm

/-! # Polynomial gate counts for the transcriber and variable-length query -/

namespace RelativizedClasses

open Complexity CircuitIteration Polynomial
open scoped BigOperators

/-- The initial row has one ordinary gate per encoded tape and control bit. -/
theorem windowInitialOraclePorts_size {k : ℕ} (M : TM k) (width arity : ℕ) (fixed : List Bool) :
    (windowInitialOraclePorts M width arity fixed).circuit.size =
      windowStateWidth k (Fintype.card M.Q) width := by
  rw [OracleCircuit.size_as_sum]
  change _ + ∑ i, (windowInitialOracleGate M width arity fixed i).oracleWires = _
  have hzero (i : Fin (windowStateWidth k (Fintype.card M.Q) width)) :
      (windowInitialOracleGate M width arity fixed i).oracleWires = 0 := by
    unfold windowInitialOracleGate
    dsimp only
    split <;> rfl
  simp only [hzero, Finset.sum_const_zero, Nat.add_zero]
  rfl

/-- The transition size is polynomial in the tape width for a fixed machine. -/
noncomputable def transitionSizePolynomial {k : ℕ} (M : TM k) : Polynomial ℕ :=
  let cells := 1 + (Polynomial.C (Fintype.card M.Q) + Polynomial.C (k + 2) * X * 3)
  let candidates := Polynomial.C (readTupleCount M) * X ^ (k + 2)
  (Polynomial.C (guardLength k + 5) + candidates) * (2 * cells + 2 + cells * candidates)

/-- One transition's unrolling has exactly the stated polynomial gate count. -/
theorem transitionSizePolynomial_eval {k : ℕ} (M : TM k) (width : ℕ) :
    (transitionSizePolynomial M).eval width =
      ((windowCircuit M width).depth + 1) * (windowCircuit M width).width := by
  simp [transitionSizePolynomial, windowCircuit, dnfWidth, dnfScratchBase, windowStateWidth,
    candidateCount]
  ring

/-- Encode the width, transition iterations, delimiter circuit, and query gate costs. -/
noncomputable def transcriberSizePolynomial {k : ℕ} (M : TM k) (clock : Polynomial ℕ)
    : Polynomial ℕ :=
  let width := X + clock + 2
  let state := 1 + (Polynomial.C (Fintype.card M.Q) + Polynomial.C (k + 2) * width * 3)
  let data := clock + (clock + 1)
  state + clock * ((transitionSizePolynomial M).comp width) +
    (clock + 6) * (3 * data + 2) + (data + 1 + 3 * (clock + 1)) * (clock + 1)

/-- The repeated transition and the single delimiter readout are charged once. -/
theorem transcriberOracleCircuit_size {k : ℕ} (M : TM k) (clock : Polynomial ℕ)
    (arity : ℕ) (fixed : List Bool) :
    (transcriberOracleCircuit M arity (clock.eval (fixed.length + arity)) fixed).size ≤
      (transcriberSizePolynomial M clock).eval (fixed.length + arity) := by
  let n := fixed.length + arity
  let time := clock.eval n
  let width := n + time + 2
  let state := windowStateWidth k (Fintype.card M.Q) width
  let raw := windowOutputDatumPorts M width arity time (by dsimp [width]; omega) fixed
  have hraw : raw.circuit.size = state + time * ((transitionSizePolynomial M).eval width) := by
    change (windowOutputOraclePorts M width arity time fixed).circuit.size = _
    let transition := windowCircuit M width
    have hwidth : 0 < transition.width := by
      change 0 < dnfWidth _ _
      unfold dnfWidth dnfScratchBase
      omega
    have hcount : transition.resultCount = transition.literalCount := rfl
    have h := OraclePorts.parallelRepeat_size transition hwidth hcount
      (windowInitialOraclePorts M width arity fixed) time
    change _ = (windowInitialOraclePorts M width arity fixed).circuit.size +
      time * (((windowCircuit M width).depth + 1) * (windowCircuit M width).width) at h
    rw [windowInitialOraclePorts_size, ← transitionSizePolynomial_eval] at h
    exact h
  have hcut : ((delimiterFlagCircuit time).depth + 1) * (delimiterFlagCircuit time).width =
      (time + 6) * (3 * oraclePrefixWidth time + 2) := by
    change (time + 2 + 2 + 1 + 1) * (2 * oraclePrefixWidth time + 2 + oraclePrefixWidth
      time * 1) = _
    ring
  unfold transcriberOracleCircuit
  rw [OracleCircuit.size_splice, OraclePorts.parallelStep_size]
  change raw.circuit.size + (((delimiterFlagCircuit time).depth + 1) * (delimiterFlagCircuit
    time).width) +
    (oraclePrefixMux time).size ≤ _
  rw [hraw, hcut]
  refine Nat.add_le_add_left (oraclePrefixMux_size_le time) _ |>.trans ?_
  simp [transcriberSizePolynomial, n, time, state, width, windowStateWidth, oraclePrefixGates,
    oraclePrefixWidth]

/-- Every FP reduction can be hardwired at all but its free address bits, then queried
with a circuit having one polynomial bound in the total input length. -/
theorem exists_fp_queryOracleCircuit {f : List Bool → List Bool} (hf : f ∈ FP) :
    ∃ sizeBound : Polynomial ℕ, ∀ (Q : Language) (fixed : List Bool) (arity : ℕ),
      ∃ circuit : OracleCircuit arity, circuit.size ≤ sizeBound.eval (fixed.length + arity) ∧
        ∀ input : Fin arity → Bool, circuit.eval Q input = true ↔ f (fixed ++ List.ofFn
          input) ∈ Q := by
  obtain ⟨k, M, clock, hM⟩ := exists_FP_clock hf
  exact ⟨transcriberSizePolynomial M clock, fun Q fixed arity =>
    ⟨transcriberOracleCircuit M arity (clock.eval (fixed.length + arity)) fixed,
      transcriberOracleCircuit_size M clock arity fixed, fun input =>
      transcriberOracleCircuit_spec hM fixed Q input⟩⟩

private theorem eval_power_bound (p : Polynomial ℕ) (degree : ℕ) :
    ∃ power : ℕ, ∀ {N x : ℕ}, 2 ≤ N → x ≤ N ^ degree → p.eval x ≤ N ^ power := by
  refine ⟨p.eval 1 + degree * p.natDegree, fun {N x} hN hx => ?_⟩
  have hpos : 1 ≤ N ^ degree := Nat.one_le_pow _ _ (by omega)
  have h : p.eval (N ^ degree) ≤ p.eval 1 * (N ^ degree) ^ p.natDegree := by
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range (x := 1), Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k hk
    rw [one_pow, Nat.mul_one]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpos (by
      rw [Finset.mem_range] at hk
      omega))
  calc
    _ ≤ p.eval (N ^ degree) := polynomial_eval_mono_nat p hx
    _ ≤ p.eval 1 * (N ^ degree) ^ p.natDegree := h
    _ ≤ N ^ p.eval 1 * (N ^ degree) ^ p.natDegree :=
      Nat.mul_le_mul_right _ ((Nat.lt_two_pow_self (n := p.eval 1)).le.trans
        (Nat.pow_le_pow_left hN _))
    _ = _ := by rw [← pow_mul, ← pow_add]

/-- A PSPACE-complete oracle decides the fixed-prefix language with polynomial-size circuits
whenever the full input length is polynomially bounded at that rank. -/
theorem exists_pspace_queryOracleCircuit {source Q : Language}
    (hs : source ∈ PSPACE) (hq : PSPACEComplete Q) (degree : ℕ) :
    ∃ exponent : ℕ, ∀ (fixed : List Bool) (arity base : ℕ),
      2 ≤ base → fixed.length + arity ≤ base ^ degree →
      ∃ circuit : OracleCircuit arity, circuit.size ≤ base ^ exponent ∧
        ∀ input : Fin arity → Bool, circuit.eval Q input = true ↔ fixed ++ List.ofFn input
          ∈ source := by
  obtain ⟨reduction⟩ := hq.2 source hs
  obtain ⟨p, hp⟩ := exists_fp_queryOracleCircuit reduction.query_mem_FP
  obtain ⟨exponent, hexp⟩ := eval_power_bound p degree
  refine ⟨exponent, fun fixed arity _ hbase hlength => ?_⟩
  obtain ⟨circuit, hsize, hval⟩ := hp Q fixed arity
  exact ⟨circuit, hsize.trans (hexp hbase hlength), fun x =>
    (hval x).trans (reduction.correct (fixed ++ List.ofFn x)).symm⟩


end RelativizedClasses

