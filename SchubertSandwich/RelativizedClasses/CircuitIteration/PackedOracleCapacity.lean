import SchubertSandwich.RelativizedClasses.CircuitIteration.PackedOracleLoopProof
import SchubertSandwich.RelativizedClasses.Lengths
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! # From a bound on packed words to the reusable oracle machine workspace -/

namespace RelativizedClasses.CircuitIteration.PackedOracleTransforms

open Complexity NatOracleMachine

variable {query : List Bool → List Bool} {advance : Bool → List Bool → List Bool}

/-- A natural-coefficient polynomial grows monotonically with its input length. -/
theorem eval_mono (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b h
  change p.eval a ≤ p.eval b
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h j)

/-- The input, query, and both possible updates fit a polynomial in the packed-word length. -/
def capacity (op : PackedOracleTransforms query advance) (bound : ℕ) : ℕ :=
  bound + 2 + op.request.timeBound.eval bound + (op.update true).timeBound.eval bound +
    (op.update false).timeBound.eval bound

/-- The capacity itself can be furnished in unary from a unary bound on the packed word. -/
theorem capacity_unary (op : PackedOracleTransforms query advance) {B : List Bool → ℕ}
    (bound : UnaryFn B) : UnaryFn (fun x => op.capacity (B x)) :=
  ((((bound.add (.const 2)).add (polynomial_eval_unary op.request.timeBound bound)).add
    (polynomial_eval_unary (op.update true).timeBound bound)).add
    (polynomial_eval_unary (op.update false).timeBound bound))

/-- Every packed run certified by a word-length bound also has a physical oracle-loop run. -/
theorem loop_run_of_length (op : PackedOracleTransforms query advance) (A : Set ℕ)
    (raw : List Bool) (word : ℕ → List Bool) (bound last : ℕ)
    (step : ∀ j ≤ last, word (j + 1) = advance (packedReply A (query (word j))) (word j))
    (length : ∀ j ≤ last + 1, (word j).length ≤ bound)
    (active : ∀ j < last, ∃ tail, word (j + 1) = false :: tail)
    (answer : Bool) (finished : word (last + 1) = finalWord answer) :
    let cap := op.capacity bound
    let entry := (op.boundary raw (word 0) cap).atState op.loop.program.qstart
    (∀ c, op.loop.reaches A entry c → c.WithinDecisionSpace raw.length (op.roundSpace cap + 2)) ∧
      ∃ endCfg, op.loop.reaches A entry endCfg ∧ op.loop.program.halted endCfg ∧
        endCfg.output.cells 1 = Γ.ofBool answer := by
  let cap := op.capacity bound
  have pos : 1 ≤ cap := by unfold cap capacity; omega
  have size (j : ℕ) (hj : j ≤ last + 1) : (word j).length + 1 ≤ cap := by
    have := length j hj
    unfold cap capacity
    omega
  have asks (j : ℕ) (hj : j ≤ last) : 1 + op.request.timeBound.eval (word j).length ≤ cap := by
    have h : op.request.timeBound.eval (word j).length ≤ op.request.timeBound.eval bound :=
      eval_mono op.request.timeBound (length j (by omega))
    unfold cap capacity
    omega
  have queryFits (j : ℕ) (hj : j ≤ last) : (query (word j)).length + 1 ≤ cap := by
    have out := op.request.computes.output_length_le (word j)
    have run := asks j hj
    omega
  have responds (j : ℕ) (hj : j ≤ last) (reply : Bool) :
      1 + (op.update reply).timeBound.eval (word j).length ≤ cap := by
    have h : (op.update reply).timeBound.eval (word j).length ≤ (op.update reply).timeBound.eval
      bound :=
      eval_mono (op.update reply).timeBound (length j (by omega))
    unfold cap capacity
    cases reply <;> omega
  exact op.loop_run A raw word cap last pos step size asks queryFits
    (fun j hj => responds j hj _) active answer finished

end RelativizedClasses.CircuitIteration.PackedOracleTransforms
