import SchubertSandwich.Permanents.CountingCookLevinSlots
import SchubertSandwich.RelativizedClasses.Lengths

/-!
# Uniform parameters for fixed-width witness tableaux

The verifier runs for its explicit polynomial budget on the zero witness template. Its position
bound and exact finite variable count are polynomial-time unary functions of the original input.
-/

noncomputable section

namespace Permanents

open Complexity

/-- The verifier budget depends only on the fixed prefix and witness width. -/
def cookLevinSteps (budget : Polynomial ℕ) (fixedPrefix : List Bool) (width : ℕ) : ℕ :=
  budget.eval (fixedPrefix ++ List.replicate width false).length

/-- The full tape-position bound is the time budget plus template length plus one. -/
def cookLevinPositions (budget : Polynomial ℕ) (fixedPrefix : List Bool) (width : ℕ) : ℕ :=
  cookLevinSteps budget fixedPrefix width + (fixedPrefix ++ List.replicate width false).length + 1

/-- The declared assignment width is the exact mixed-radix box at the common witness parameters. -/
def cookLevinWitnessVariables (states : ℕ) (budget : Polynomial ℕ)
    (fixedPrefix : List Bool) (width : ℕ) : ℕ :=
  cookLevinVariableCount states (cookLevinSteps budget fixedPrefix width)
    (cookLevinPositions budget fixedPrefix width)

/-- Effective prefixes and witness widths give an effective verifier step bound. -/
theorem cookLevinSteps_unary (budget : Polynomial ℕ)
    {fixedPrefix : List Bool → List Bool} {width : List Bool → ℕ}
    (hprefix : fixedPrefix ∈ FP) (hwidth : UnaryFn width) :
    UnaryFn fun x => cookLevinSteps budget (fixedPrefix x) (width x) :=
  RelativizedClasses.polynomial_eval_unary budget
    (UnaryFn.length (Cobham.appendFn_mem_FP hprefix (hwidth.replicate_mem_FP false)))

/-- The common tape-position bound is effective in unary polynomial time. -/
theorem cookLevinPositions_unary (budget : Polynomial ℕ)
    {fixedPrefix : List Bool → List Bool} {width : List Bool → ℕ}
    (hprefix : fixedPrefix ∈ FP) (hwidth : UnaryFn width) :
    UnaryFn fun x => cookLevinPositions budget (fixedPrefix x) (width x) :=
  ((cookLevinSteps_unary budget hprefix hwidth).add
    (UnaryFn.length (Cobham.appendFn_mem_FP hprefix (hwidth.replicate_mem_FP false)))).add
      (UnaryFn.const 1)

/-- The exact finite assignment width is itself a unary polynomial-time function. -/
theorem cookLevinWitnessVariables_unary (states : ℕ) (budget : Polynomial ℕ)
    {fixedPrefix : List Bool → List Bool} {width : List Bool → ℕ}
    (hprefix : fixedPrefix ∈ FP) (hwidth : UnaryFn width) :
    UnaryFn fun x => cookLevinWitnessVariables states budget (fixedPrefix x) (width x) := by
  have hsteps := cookLevinSteps_unary budget hprefix hwidth
  have hpositions := cookLevinPositions_unary budget hprefix hwidth
  exact ((((UnaryFn.const 4).mul (hsteps.add (UnaryFn.const 1))).mul
    (UnaryFn.const (max states 3))).mul (hpositions.add (UnaryFn.const 2))).mul (UnaryFn.const 4)

end Permanents
