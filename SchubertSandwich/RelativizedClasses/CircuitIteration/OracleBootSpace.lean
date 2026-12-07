import SchubertSandwich.RelativizedClasses.CircuitIteration.OracleBootDecision

/-! # A polynomial bound for physical startup and all subsequent oracle rounds -/

namespace RelativizedClasses.CircuitIteration.OracleBootLayout

open Complexity Polynomial NatOracleMachine PackedOracleTransforms

noncomputable section

variable {query : List Bool → List Bool} {advance : Bool → List Bool → List Bool}
  {op : PackedOracleTransforms query advance} {bound : Polynomial ℕ} (s : OracleBootLayout op bound)

private def capacityPolynomial : Polynomial ℕ :=
  bound + 2 + op.request.timeBound.comp bound + (op.update true).timeBound.comp bound +
    (op.update false).timeBound.comp bound

private theorem capacityPolynomial_eval (n : ℕ) :
    (capacityPolynomial (op := op) (bound := bound)).eval n = op.capacity (bound.eval n) := by
  simp only [capacityPolynomial, PackedOracleTransforms.capacity, Polynomial.eval_add,
    Polynomial.eval_comp,
    Polynomial.eval_ofNat]

/-- A peak covering the complete bounded copy and all once-only transforms. -/
def peakPolynomial : Polynomial ℕ :=
  X + bound + capacityPolynomial (op := op) (bound := bound) + s.quota.timeBound +
    s.capacity.timeBound + s.seed.timeBound.comp (bound + 1) + 8

/-- The total polynomial includes initialization and all repeated membership rounds. -/
def workspacePolynomial : Polynomial ℕ :=
  3 * s.peakPolynomial + 7 +
    Polynomial.C (5 * op.tapeCount + 40) * (capacityPolynomial (op := op) (bound := bound) + 5)

/-- The peak applies on every input sharing the same two-field header. -/
theorem bootBudget_peak (rank len tail : List Bool)
    (enough : (pair rank (pair len [])).length ≤ bound.eval (pair rank (pair len [])).length) :
    s.BootBudget rank len tail (s.peakPolynomial.eval (pair rank (pair len [])).length) := by
  let n := (pair rank (pair len [])).length
  let h := n + bound.eval n + op.capacity (bound.eval n) + s.quota.timeBound.eval n +
    s.capacity.timeBound.eval n + s.seed.timeBound.eval (bound.eval n + 1) + 8
  have e : s.peakPolynomial.eval n = h := by
    simp only [h, peakPolynomial, eval_add, eval_X, eval_comp, eval_one, eval_ofNat,
      capacityPolynomial_eval]
  have t : s.seed.timeBound.eval
      ((pair rank (pair len tail)).take (bound.eval n + 1)).length ≤
      s.seed.timeBound.eval (bound.eval n + 1) := by
    apply eval_mono
    exact List.length_take_le ..
  change s.BootBudget rank len tail (s.peakPolynomial.eval n)
  rw [e]
  exact ⟨by dsimp [h, n]; omega, enough, by dsimp [h, n]; omega, by dsimp [h, n]; omega,
    by dsimp [h, n]; omega, by dsimp [h, n]; omega, by dsimp [h, n] at *; omega⟩

/-- The single physical machine runs within a polynomial in its short header length. -/
theorem decides_from_packed_polynomial (p : OracleRecordProgram)
    {op : PackedOracleTransforms p.packedRequest (fun reply => recordWordRound (p.afterReply
      reply))}
    (s : OracleBootLayout op bound) (A : Set ℕ) (rank len tail : List Bool) (answer : Bool)
    (enough : (pair rank (pair len [])).length ≤ bound.eval (pair rank (pair len [])).length) :
    let raw := pair rank (pair len tail)
    let header := (pair rank (pair len [])).length
    let limit := bound.eval header
    (raw.length + 2 ≤ limit → p.PackedDecidesWithin A raw answer limit) →
    (limit < raw.length + 2 → answer = false) →
    s.machine.decidesBitWithin A raw answer (s.workspacePolynomial.eval header) := by
  intro raw header limit short reject
  let peak := s.peakPolynomial.eval header
  have decided := s.decides_from_packed p A rank len tail answer peak
    (s.bootBudget_peak rank len tail enough) short reject
  have width : max (3 * peak + 5) (op.roundSpace (op.capacity limit) + 2) ≤
      s.workspacePolynomial.eval header := by
    simp only [workspacePolynomial, eval_add, eval_mul, eval_ofNat, eval_C,
      capacityPolynomial_eval, roundSpace]
    apply max_le <;> dsimp only [peak, limit] <;> omega
  exact ⟨fun c h => decisionWindow_mono (decided.1 c h) width, decided.2⟩

end

end RelativizedClasses.CircuitIteration.OracleBootLayout
