import SchubertSandwich.StrongHardness.HardnessHypothesis
import SchubertSandwich.RelativizedClasses.SeedPadding
import Mathlib.Data.Nat.Log

/-! # Uniform pseudorandom generator specifications

Generators act on fixed-width words. Their ordinary machine receives the unary
output length paired with the seed. Security compares finite acceptance fractions
and is uniform across the allowed advice strings at a given output length.
-/

namespace StrongHardness

open Complexity RelativizedClasses

/-- A family of binary generators with a specified seed width at each output length. -/
structure Generator where
  /-- The number of bits drawn uniformly to produce an output of the given width. -/
  seedLength : ℕ → ℕ
  /-- The output of the generator for a specified length and seed. -/
  evaluate : ℕ → List Bool → List Bool
  /-- A seed of the specified width produces an output of the requested width. -/
  outputLength : ∀ n seed, seed.length = seedLength n → (evaluate n seed).length = n

/-- This family is evaluated by one ordinary deterministic machine within the specified clock. -/
def Generator.EvaluateInTime (G : Generator) (clock : ℕ → ℕ) : Prop :=
  ∃ (k : ℕ) (M : TM k) (C : ℕ), 0 < C ∧
    ∀ n seed, seed.length = G.seedLength n →
      PrintsWithin M (pair (List.replicate n true) seed) (G.evaluate n seed) (C * (clock n + 1))

/-- A Boolean test by one deterministic oracle machine, with a separate advice string. -/
structure OracleTest where
  /-- The number of work tapes in addition to the query and advice tapes. -/
  workTapes : ℕ
  /-- The same finite-control program is used on every input length. -/
  machine : TimedOracleMachine workTapes

/-- The oracle test accepts when its machine halts and writes the one-bit yes output. -/
def OracleTest.Accepts (D : OracleTest) (oracle : Language) (input advice : List Bool) : Prop :=
  ∃ steps, D.machine.PrintsAt oracle input advice [true] steps

/-- All allowed inputs and advice are decided within a common time bound. -/
def OracleTest.DecidesInTime (D : OracleTest) (oracle : Language)
    (clock adviceWidth : ℕ → ℕ) : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ input advice : List Bool, advice.length ≤ adviceWidth input.length →
    ∃ verdict : Bool, D.machine.PrintsWithin oracle input advice [verdict]
      (C * (clock input.length + 1))

/-- The absolute difference between generated and uniform acceptance fractions. -/
noncomputable def Generator.error (G : Generator) (D : OracleTest) (oracle : Language)
    (n : ℕ) (advice : List Bool) : ℝ :=
  |seedFraction (G.seedLength n) (fun seed => D.Accepts oracle (G.evaluate n seed) advice) -
    seedFraction n (fun input => D.Accepts oracle input advice)|

/-- The logarithmic-seed generator secure against clocked SAT tests with up to three times
the input width in advice bits. Its printing time is polynomial in the test clock. -/
structure LongGeneratorSpec (clock : ℕ → ℕ) (G : Generator) : Prop where
  /-- The seed width is at most a constant times the ceiling of the binary logarithm. -/
  seedBound : ∃ c : ℕ, ∀ n, G.seedLength n ≤ c * Nat.clog 2 (n + 1)
  /-- There is one deterministic printing algorithm with polynomial overhead. -/
  timeBound : ∃ d : ℕ, G.EvaluateInTime (fun n => (clock n + 1) ^ d)
  /-- Each clocked test has error at most reciprocal output length, eventually and uniformly
  across all its allowed advice words. -/
  secure : ∀ (D : OracleTest), D.DecidesInTime SAT.language clock (3 * ·) →
    ∃ threshold : ℕ, ∀ n ≥ threshold, ∀ advice : List Bool, advice.length ≤ 3 * n →
      G.error D SAT.language n advice ≤ (1 : ℝ) / n

/-- The shorter-seed generator secure against uniform polynomial-clock SAT tests. -/
structure ShortGeneratorSpec (degree : ℕ) (G : Generator) : Prop where
  /-- The seed width is at most a constant times the iterated binary logarithm. -/
  seedBound : ∃ c : ℕ, ∀ n, G.seedLength n ≤ c * Nat.clog 2 (Nat.clog 2 (n + 1) + 1)
  /-- The printer has polynomial running time in the output length. -/
  timeBound : ∃ d : ℕ, G.EvaluateInTime (fun n => (n + 1) ^ d)
  /-- Error is bounded by a reciprocal logarithm at all sufficiently large lengths. -/
  secure : ∀ (D : OracleTest), D.DecidesInTime SAT.language (fun n => (n + 1) ^ degree) 0 →
    ∃ C threshold : ℕ, ∀ n ≥ threshold,
      G.error D SAT.language n [] ≤ (C : ℝ) / Nat.clog 2 (n + 1)

end StrongHardness
