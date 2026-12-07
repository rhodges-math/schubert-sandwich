import SchubertSandwich.Paper.ConditionalBox.SlabConstraintRead
import SchubertSandwich.Paper.ConditionalBox.SlabConstraintDegree
import SchubertSandwich.RealAlgebraicSets.RescaledSlack
import SchubertSandwich.RealAlgebraicSets.AlgebraicZeroSets

/-! # The bounded constraint polynomial for a coordinate projection -/

noncomputable section

namespace Sandwich

open MvPolynomial RealAlgebraicSets Set
open scoped BigOperators Classical

variable {d : ℕ}

/-- The chart, interval, normal and rescaled slack coordinates. -/
abbrev BoxSlabLiftCoordinates (face : BoxSlabFace d) :=
  BoxSlabCoordinates d ⊕ BoxSlabInequality face

/-- Equation (6.18) with the same scale applied to all slack coordinates. -/
def boxSlabConstraintPolynomial (p : Fin d → MvPolynomial (Fin d) ℝ)
    (box : TargetSlab d) (radial : Fin d → Bool) (face : BoxSlabFace d) (τ scale : ℝ) :
    MvPolynomial (BoxSlabLiftCoordinates face) ℝ :=
  rescaledSlackPolynomial (slabBoxEqualities p box face) (slabBoxInequalities p box radial face τ)
    scale

/-- The formula is the sum of squares of the cleared equalities and the rescaled slack equations. -/
theorem boxSlabConstraintPolynomial_eq (p : Fin d → MvPolynomial (Fin d) ℝ)
    (box : TargetSlab d) (radial : Fin d → Bool) (face : BoxSlabFace d) (τ scale : ℝ) :
    boxSlabConstraintPolynomial p box radial face τ scale =
      (∑ i, (rename Sum.inl (slabBoxEqualities p box face i)) ^ 2) +
        ∑ j, (rename Sum.inl (slabBoxInequalities p box radial face τ j) -
          (C scale * X (.inr j)) ^ 2) ^ 2 := rfl

/-- A common scale puts the zero set in the unit box without changing the projected chart,
interval and normal coordinates. -/
theorem boxSlabConstraintPolynomial_spec (p : Fin d → MvPolynomial (Fin d) ℝ)
    (hp : ∀ i, (p i).totalDegree ≤ 2 * d) (box : TargetSlab d) (hbox : box.Valid)
    (radial : Fin d → Bool) (face : BoxSlabFace d) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ scale ≥ (1 : ℝ),
      let P := boxSlabConstraintPolynomial p box radial face τ scale
      Fintype.card (BoxSlabLiftCoordinates face) ≤ 8 * d ∧
      P.totalDegree ≤ 16 * d + 4 ∧
      (∀ z : BoxSlabLiftCoordinates face → ℝ, aeval z P = 0 → ∀ i, |z i| ≤ 1) ∧
      (fun z : BoxSlabLiftCoordinates face → ℝ => z ∘ Sum.inl) '' {z | aeval z P = 0} =
        slabBoxFeasible (slabBoxRationalMap p) box radial face τ := by
  let H := slabBoxEqualities p box face
  let G := slabBoxInequalities p box radial face τ
  have heq : weakZeroSet H G = slabBoxFeasible (slabBoxRationalMap p) box radial face τ :=
    weakZeroSet_slabBox p box hbox radial face hτ
  have hbox' (x) (hx : x ∈ weakZeroSet H G) (i) : |x i| ≤ 1 :=
    slabBoxFeasible_inBox (heq ▸ hx) i
  let K : Set (BoxSlabCoordinates d → ℝ) := Icc (-1) 1
  have hsub : weakZeroSet H G ⊆ K := fun x hx =>
    ⟨fun i => (abs_le.mp (hbox' x hx i)).1, fun i => (abs_le.mp (hbox' x hx i)).2⟩
  obtain ⟨scale, hs, hscale⟩ := exists_commonSlackScale G (K := K) isCompact_Icc
  obtain ⟨hbound, hproject⟩ := rescaledSlackPolynomial_lift H G hs hbox'
    (fun x hx => hscale x (hsub hx))
  have hd := rescaledSlackPolynomial_degree (D := 8 * d + 2) (by omega)
    H G scale (slabBoxEqualities_degree p hp box face)
    (slabBoxInequalities_degree p hp box radial face τ)
  exact ⟨scale, hs, boxSlab_variableCount face, hd.trans (by omega), hbound, hproject.trans heq⟩

/-- A single polynomial on Euclidean coordinates presenting the bounded box slab. -/
structure BoxSlabAlgebraicLift (f : (Fin d → ℝ) → Fin d → ℝ) (box : TargetSlab d)
    (radial : Fin d → Bool) (face : BoxSlabFace d) (τ : ℝ) where
  /-- The total number of coordinates, including the slacks. -/
  dimension : ℕ
  /-- The coordinate count is bounded linearly in the box dimension. -/
  dimension_le : dimension ≤ 8 * d
  /-- The polynomial in the original and slack coordinates. -/
  polynomial : MvPolynomial (Fin dimension) ℝ
  /-- The equation has degree bounded linearly in the box dimension. -/
  degree_le : polynomial.totalDegree ≤ 16 * d + 4
  /-- The original coordinates are carried without a change of scale. -/
  original : BoxSlabCoordinates d ↪ Fin dimension
  /-- The zero set lies in the unit coordinate box. -/
  inBox : ∀ z ∈ algebraicZeroSet polynomial, ∀ i, |z.ofLp i| ≤ 1
  /-- Forgetting the slacks recovers precisely the feasible triples. -/
  projects_eq : (fun z : EuclideanSpace ℝ (Fin dimension) => z.ofLp ∘ original) ''
    algebraicZeroSet polynomial = slabBoxFeasible f box radial face τ

/-- Reindex the bounded sum of squares as a polynomial on Euclidean coordinates. -/
theorem exists_boxSlabAlgebraicLift (p : Fin d → MvPolynomial (Fin d) ℝ)
    (hp : ∀ i, (p i).totalDegree ≤ 2 * d) (box : TargetSlab d) (hbox : box.Valid)
    (radial : Fin d → Bool) (face : BoxSlabFace d) {τ : ℝ} (hτ : 0 ≤ τ) :
    Nonempty (BoxSlabAlgebraicLift (slabBoxRationalMap p) box radial face τ) := by
  obtain ⟨scale, _, hN, hdegree, hbound, hproject⟩ :=
    boxSlabConstraintPolynomial_spec p hp box hbox radial face hτ
  let P := boxSlabConstraintPolynomial p box radial face τ scale
  let N := Fintype.card (BoxSlabLiftCoordinates face)
  let e : BoxSlabLiftCoordinates face ≃ Fin N := Fintype.equivFin _
  let orig : BoxSlabCoordinates d ↪ Fin N := ⟨e ∘ Sum.inl, e.injective.comp Sum.inl_injective⟩
  have hread (x : EuclideanSpace ℝ (Fin N)) :
      x ∈ algebraicZeroSet (rename e P) ↔ aeval (x.ofLp ∘ e) P = 0 := by
    change eval x.ofLp (rename e P) = 0 ↔ _
    rw [← aeval_eq_eval, aeval_rename]
  refine ⟨⟨N, hN, rename e P, (totalDegree_rename_le _ _).trans hdegree, orig, ?_, ?_⟩⟩
  · intro x hx i
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
      hbound (x.ofLp ∘ e) ((hread x).mp hx) (e.symm i)
  · ext z
    rw [← hproject]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.ofLp ∘ e, (hread x).mp hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      let y : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (x ∘ e.symm)
      have hy : y.ofLp ∘ e = x := by
        funext i
        simp [y]
      refine ⟨y, (hread y).mpr (hy.symm ▸ hx), ?_⟩
      funext i
      exact congrFun hy (.inl i)

end Sandwich
