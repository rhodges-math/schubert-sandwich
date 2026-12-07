import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Nat.Log
import Mathlib.Topology.EMetricSpace.BoundedVariation
import SchubertSandwich.PolynomialSystems.Renegar

/-! # Algebraic zero sets and curve graphs

The real zero set is given in Euclidean coordinates. A curve graph can be
described by signs with an auxiliary coordinate for an algebraic branch.
-/

namespace RealAlgebraicSets

open PolynomialSystems
open scoped ENNReal

variable {k : ℕ}

/-- The real zero set in Euclidean coordinates. -/
def algebraicZeroSet (p : MvPolynomial (Fin k) ℝ) : Set (EuclideanSpace ℝ (Fin k)) :=
  {x | MvPolynomial.eval x.ofLp p = 0}

/-- A bounded-degree description of a parametrized curve segment by signs
with one algebraic branch parameter. -/
def CurvePieceGraph (degree : ℕ) (γ : ℝ → EuclideanSpace ℝ (Fin k)) (a b : ℝ) : Prop :=
  ∃ (atoms : ℕ) (p : Fin atoms → MvPolynomial (Fin (k + 1 + 1)) ℝ)
    (sign : Fin atoms → SignTest) (formula : SignFormula atoms),
      (∀ i, (p i).totalDegree ≤ degree) ∧
      ∀ t ∈ Set.Ioo a b, ∀ y : EuclideanSpace ℝ (Fin k),
        y = γ t ↔ ∃ u : ℝ, formula.holds (fun i =>
          (sign i).holds (MvPolynomial.eval (Fin.cons u (Fin.cons t y.ofLp)) (p i)))

end RealAlgebraicSets
