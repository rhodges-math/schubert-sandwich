import SchubertSandwich.RelativizedClasses.TimedOracleMachine
import Complexitylib.SAT.Language
import Mathlib.Data.Nat.Bits

/-! # Strong hardness for binary words

One exponent is shared across all time and output bounds. Each eligible clock admits
a uniform deterministic printer. Any fixed SAT-oracle machine eventually fails to
print its word within the shorter clock, uniformly over the permitted advice strings.
The rational exponent is expressed using integer powers.
-/

namespace StrongHardness

open Complexity RelativizedClasses

/-- An ordinary Turing machine prints one word within the given time bound. -/
def PrintsWithin {k : ℕ} (M : TM k) (input output : List Bool) (bound : ℕ) : Prop :=
  ∃ time ≤ bound, ∃ c, M.reachesIn time (M.initCfg input) c ∧ M.halted c ∧
    c.output.HasOutput output

/-- There is one ordinary Turing machine printing a family on unary inputs in the given time. -/
def UnaryPrinter (word : ℕ → List Bool) (time : ℕ → ℕ) : Prop :=
  ∃ (k : ℕ) (M : TM k) (C : ℕ), 0 < C ∧
    ∀ n, PrintsWithin M (List.replicate n true) (word n) (C * (time n + 1))

/-- A time-constructible bound can be written in binary from the unary input in its own time. -/
def TimeConstructible (time : ℕ → ℕ) : Prop :=
  UnaryPrinter (fun n => (time n).bits) time

/-- A length bound grows at most polynomially. -/
def PolynomiallyBounded (bound : ℕ → ℕ) : Prop :=
  ∃ C d : ℕ, ∀ n, bound n ≤ C * (n + 1) ^ d

/-- A clock is bounded by a single exponential in the input length. -/
def ExponentiallyBounded (bound : ℕ → ℕ) : Prop :=
  ∃ C : ℕ, ∀ n, bound n ≤ 2 ^ (C * (n + 1))

/-- The deterministic printing clock and output length admitted by strong hardness. -/
structure HardnessBounds (time length : ℕ → ℕ) : Prop where
  /-- The time bound is time constructible. -/
  timeConstructible : TimeConstructible time
  /-- The output length is time constructible. -/
  lengthConstructible : TimeConstructible length
  /-- The time bound has at most exponential growth. -/
  timeExponential : ExponentiallyBounded time
  /-- The clock permits reading the unary input. -/
  timeLower : ∀ n, n ≤ time n
  /-- The output has at least as many bits as the unary input. -/
  lengthLower : ∀ n, n ≤ length n
  /-- The output length has at most polynomial growth. -/
  lengthPolynomial : PolynomiallyBounded length
  /-- The clock permits printing the entire output with a constant factor in time. -/
  lengthFitsClock : ∃ C : ℕ, ∀ n, length n ≤ C * time n
  /-- A polynomial clock only requires hard words of the unary input length. -/
  polynomialLength : PolynomiallyBounded time → ∀ n, length n = n

/-- Eventual hardness of a word family against all fixed SAT-oracle printers with short advice.

The exponent is `p / q`. The condition `a ^ q ≤ b ^ p` expresses `a ≤ b ^ (p / q)`
when `q` is positive. The same length cutoff works for all permitted advice for a fixed machine.
-/
def HardForSATPrinters (p q : ℕ) (time length : ℕ → ℕ) (word : ℕ → List Bool) : Prop :=
  ∀ (k : ℕ) (M : TimedOracleMachine k), ∃ threshold : ℕ,
    ∀ n ≥ threshold, ∀ advice : List Bool, advice.length ^ q ≤ length n ^ p →
      ∀ steps : ℕ, steps ^ q ≤ time n ^ p →
        ¬ M.PrintsAt SAT.language (List.replicate n true) advice (word n) steps

/-- The strong hardness hypothesis for a SAT oracle and a single exponential printing clock. -/
def StrongHardnessNP : Prop :=
  ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ ∀ time length : ℕ → ℕ, HardnessBounds time length →
    ∃ word : ℕ → List Bool, (∀ n, (word n).length = length n) ∧
      UnaryPrinter word time ∧ HardForSATPrinters p q time length word

end StrongHardness
