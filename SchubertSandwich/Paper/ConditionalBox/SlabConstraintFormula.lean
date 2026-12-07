import SchubertSandwich.Paper.ConditionalBox.ChartSlabProjection

/-! # The constraint polynomial and its projected values -/

noncomputable section

namespace Sandwich

open MvPolynomial RealAlgebraicSets Schubert.FinPermutation
open scoped BigOperators Classical

local notation "d[" n "]" => (2 * (n * n))

/-- The constraint polynomial is the sum of the squared equations and slack equations.
A common scale bounds the lift and preserves the feasible coordinates and projected values. -/
theorem boxSlabConstraintPolynomial_display :
    (∀ {d : ℕ} (p : Fin d → MvPolynomial (Fin d) ℝ) (box : TargetSlab d)
      (radial : Fin d → Bool) (face : BoxSlabFace d) (τ scale : ℝ),
      boxSlabConstraintPolynomial p box radial face τ scale =
        (∑ l, (rename Sum.inl (slabBoxEqualities p box face l)) ^ 2) +
          ∑ m, (rename Sum.inl (slabBoxInequalities p box radial face τ m) -
            (C scale * X (.inr m)) ^ 2) ^ 2) ∧
    (∀ {d : ℕ} (p : Fin d → MvPolynomial (Fin d) ℝ), (∀ i, (p i).totalDegree ≤ 2 * d) →
      ∀ (box : TargetSlab d), box.Valid → ∀ (radial : Fin d → Bool) (face : BoxSlabFace d) {τ : ℝ},
        0 ≤ τ → ∃ scale ≥ (1 : ℝ),
          let P := boxSlabConstraintPolynomial p box radial face τ scale
          Fintype.card (BoxSlabLiftCoordinates face) ≤ 8 * d ∧
          P.totalDegree ≤ 16 * d + 4 ∧
          (∀ z : BoxSlabLiftCoordinates face → ℝ, aeval z P = 0 → ∀ j, |z j| ≤ 1) ∧
          (fun z : BoxSlabLiftCoordinates face → ℝ => z ∘ Sum.inl) '' {z | aeval z P = 0} =
            slabBoxFeasible (slabBoxRationalMap p) box radial face τ) ∧
    (∀ {n : ℕ} (chart : TargetChart n) (u v w : Equiv.Perm (Fin n))
      (bal : length w = length u + length v) {p : Fin d[n] → MvPolynomial (Fin d[n]) ℝ},
      slabBoxRationalMap p = targetBoxMap chart.negative u v w bal →
      ∀ {box : TargetSlab d[n]} {τ : ℝ}
        (L : BoxSlabAlgebraicLift (slabBoxRationalMap p) box
          TargetChart.slabRadial chart.slabFace τ)
        [DecidableEq chart.Free], box.Valid → 0 ≤ τ →
        (fun z : EuclideanSpace ℝ (Fin L.dimension) =>
          targetSlabOutput box (chart.map u v w bal) τ
            (z.ofLp ∘ chart.slabCoordinates L.original)) ''
          algebraicZeroSet L.polynomial = box.admissibleProjection chart (chart.map u v w bal) τ) :=
  ⟨@boxSlabConstraintPolynomial_eq, @boxSlabConstraintPolynomial_spec,
    @TargetChart.slabLift_output_image⟩

end Sandwich
