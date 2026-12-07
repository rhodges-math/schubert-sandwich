import SchubertSandwich.RealAlgebraicSets.NormalizedPolynomialLift
import SchubertSandwich.Paper.ConditionalTargetLiftRealization
import SchubertSandwich.RealAlgebraicSets.AlgebraicZeroSets

/-! # A bounded quartic lift for each signed chart slab -/

noncomputable section

namespace Sandwich

open MvPolynomial RealAlgebraicSets Set PolynomialSystems
open scoped Classical

/-- A quartic real zero set with the chart, normal and offset coordinates unchanged. -/
structure TargetSlabAlgebraicLift {ι : Type*} [DecidableEq ι] {d : ℕ} (box : TargetSlab d)
    (domain : Set (ι → ℝ)) (f : (ι → ℝ) → Fin d → ℝ) (τ : ℝ) (atIndex : Fin d)
    (negative : Bool) where
  /-- The original, gate and square slack coordinate count. -/
  dimension : ℕ
  /-- A single polynomial defining the lifted set. -/
  polynomial : MvPolynomial (Fin dimension) ℝ
  /-- Squaring the quadratic equality constraints gives degree at most four. -/
  degree_le : polynomial.totalDegree ≤ 4
  /-- Distinct original coordinates are carried without changing their scale. -/
  original : TargetSlabOriginal ι d ↪ Fin dimension
  /-- The normalized zero set lies inside the coordinate unit box. -/
  inBox : ∀ z ∈ algebraicZeroSet polynomial, ∀ i, |z.ofLp i| ≤ 1
  /-- Forgetting gate and slack coordinates gives exactly the signed slab. -/
  projects_eq : (fun z : EuclideanSpace ℝ (Fin dimension) => z.ofLp ∘ original) ''
    algebraicZeroSet polynomial = TargetSlabSignedDomain box domain f τ atIndex negative

end Sandwich
