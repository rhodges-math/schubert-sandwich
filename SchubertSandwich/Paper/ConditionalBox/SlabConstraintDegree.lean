import SchubertSandwich.Paper.ConditionalBox.SlabConstraintPolynomials
import SchubertSandwich.PolynomialSystems.Elimination.JacobianHomogeneous

/-! # Degree and dimension bounds for the cleared box constraints -/

noncomputable section

namespace Sandwich

open MvPolynomial PolynomialSystems
open scoped BigOperators Classical

private theorem slab_squareX_degree {α : Type*} (i : α) :
    ((X i : MvPolynomial α ℝ) ^ 2).totalDegree ≤ 2 :=
  (totalDegree_pow _ _).trans (by simp)

private theorem slab_one_sub_X_degree {α : Type*} (i : α) :
    (1 - X i : MvPolynomial α ℝ).totalDegree ≤ 1 :=
  (totalDegree_sub _ _).trans (by simp)

private theorem slab_one_sub_square_degree {α : Type*} (i : α) :
    (1 - X i ^ 2 : MvPolynomial α ℝ).totalDegree ≤ 2 :=
  (totalDegree_sub _ _).trans (max_le (by simp) (slab_squareX_degree i))

variable {d : ℕ}

private theorem slab_rename_degree (p : MvPolynomial (Fin d) ℝ) :
    (rename Sum.inl p : MvPolynomial (BoxSlabCoordinates d) ℝ).totalDegree ≤ p.totalDegree :=
  totalDegree_rename_le _ _

/-- Each variable contributes a quadratic factor to the common denominator. -/
theorem slabBoxDenominator_degree : (slabBoxDenominator d).totalDegree ≤ 2 * d := by
  unfold slabBoxDenominator
  apply (totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ _ : Fin d, 2 := Finset.sum_le_sum fun j _ =>
      (totalDegree_add _ _).trans (max_le (by simp) (slab_squareX_degree j))
    _ = 2 * d := by simp [Nat.mul_comm]

/-- Clearing the quotient derivative uses two factors of degree at most twice the dimension. -/
theorem slabBoxPartialNumerator_degree (p : Fin d → MvPolynomial (Fin d) ℝ)
    (hp : ∀ i, (p i).totalDegree ≤ 2 * d) (i j : Fin d) :
    (slabBoxPartialNumerator p i j).totalDegree ≤ 4 * d := by
  have hq : (slabBoxDenominator d).totalDegree ≤ 2 * d := slabBoxDenominator_degree
  have hpi := hp i
  have hdp := (pderiv_totalDegree_lt (p i) j).trans ((Nat.sub_le _ _).trans (hp i))
  have hdq := (pderiv_totalDegree_lt (slabBoxDenominator d) j).trans ((Nat.sub_le _ _).trans hq)
  apply (totalDegree_sub _ _).trans
  refine max_le ((totalDegree_mul _ _).trans ?_) ((totalDegree_mul _ _).trans ?_) <;> omega

/-- Contracting the derivative with the normal adds one to the cleared degree bound. -/
theorem slabBoxNormalNumerator_degree (p : Fin d → MvPolynomial (Fin d) ℝ)
    (hp : ∀ i, (p i).totalDegree ≤ 2 * d) (j : Fin d) :
    (slabBoxNormalNumerator p j).totalDegree ≤ 4 * d + 1 := by
  unfold slabBoxNormalNumerator
  apply totalDegree_finsetSum_le
  intro i _
  have h := (slab_rename_degree (slabBoxPartialNumerator p i j)).trans
    (slabBoxPartialNumerator_degree p hp i j)
  refine (totalDegree_mul _ _).trans ?_
  simp only [totalDegree_X]
  omega

private theorem slab_interval_degree (p : MvPolynomial (Fin d) ℝ)
    (hp : p.totalDegree ≤ 2 * d) (i : Fin d) (center width : ℝ) :
    (rename Sum.inl p -
      (C center + C width * X (.inr (.inl i))) * rename Sum.inl (slabBoxDenominator d) :
      MvPolynomial (BoxSlabCoordinates d) ℝ).totalDegree ≤ 8 * d + 2 := by
  have h1 := (slab_rename_degree p).trans hp
  have h2 := (slab_rename_degree (slabBoxDenominator d)).trans slabBoxDenominator_degree
  have hl : (C center + C width *
      X (.inr (.inl i)) : MvPolynomial (BoxSlabCoordinates d) ℝ).totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans (by simp)))
  apply (totalDegree_sub _ _).trans
  exact max_le (h1.trans (by omega)) ((totalDegree_mul _ _).trans
    ((Nat.add_le_add hl h2).trans (by omega)))

private theorem slab_normalization_degree :
    (∏ i : Fin d, (1 - X (.inr (.inr i)) ^ 2 :
      MvPolynomial (BoxSlabCoordinates d) ℝ)).totalDegree ≤ 2 * d := by
  apply (totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ _ : Fin d, 2 := Finset.sum_le_sum fun i _ =>
      slab_one_sub_square_degree (.inr (.inr i) : BoxSlabCoordinates d)
    _ = 2 * d := by simp [Nat.mul_comm]

private theorem slab_fixed_degree (i : Fin d) (e : Bool) :
    (X (.inl i) - if e then 1 else 0 : MvPolynomial (BoxSlabCoordinates d) ℝ).totalDegree ≤ 1 := by
  cases e
  · simpa only [Bool.false_eq_true, ite_false, sub_zero] using
      (totalDegree_X (R := ℝ) (.inl i : BoxSlabCoordinates d)).le
  · exact (totalDegree_sub _ _).trans (by simp)

/-- All box equality constraints fit the common bound used for the inequalities. -/
theorem slabBoxEqualities_degree (p : Fin d → MvPolynomial (Fin d) ℝ)
    (hp : ∀ i, (p i).totalDegree ≤ 2 * d) (box : TargetSlab d) (face : BoxSlabFace d)
    (k : BoxSlabEquality box.pivot face) :
    (slabBoxEqualities p box face k).totalDegree ≤ 8 * d + 2 := by
  rcases k with i | (_ | (r | j))
  · exact slab_interval_degree (p i.val) (hp i.val) i.val (box.center i.val) (box.halfWidth i.val)
  · exact slab_normalization_degree.trans (show 2 * d ≤ 8 * d + 2 by omega)
  · exact (slab_fixed_degree r.val.1 r.val.2).trans (show 1 ≤ 8 * d + 2 by omega)
  · exact (slabBoxNormalNumerator_degree p hp j.val).trans (show 4 * d + 1 ≤ 8 * d + 2 by omega)

private theorem slab_coordinate_degree {α : Type*} (i : α) (radial : Bool) :
    (if radial then X i * (1 - X i) else 1 - X i ^ 2 : MvPolynomial α ℝ).totalDegree ≤ 2 := by
  cases radial
  · exact slab_one_sub_square_degree i
  · exact (totalDegree_mul _ _).trans
      (Nat.add_le_add (totalDegree_X (R := ℝ) i).le (slab_one_sub_X_degree i))

private theorem slab_bin_degree {α : Type*} (i : α) (lo hi : ℝ) (upper : Bool) :
    (if upper then C (hi ^ 2) - X i ^ 2 else X i ^ 2 - C (lo ^ 2) :
      MvPolynomial α ℝ).totalDegree ≤ 2 := by
  have hC (a : ℝ) : (C (a ^ 2) : MvPolynomial α ℝ).totalDegree ≤ 2 :=
    (totalDegree_C _).le.trans (Nat.zero_le _)
  cases upper
  · exact (totalDegree_sub _ _).trans (max_le (slab_squareX_degree i) (hC lo))
  · exact (totalDegree_sub _ _).trans (max_le (hC hi) (slab_squareX_degree i))

private theorem slab_normal_bound_degree (p : Fin d → MvPolynomial (Fin d) ℝ)
    (hp : ∀ i, (p i).totalDegree ≤ 2 * d) (j : Fin d) (c : ℝ) :
    (C c * (rename Sum.inl (slabBoxDenominator d)) ^ 4 -
      (slabBoxNormalNumerator p j) ^ 2 : MvPolynomial (BoxSlabCoordinates d) ℝ).totalDegree ≤
      8 * d + 2 := by
  have hq := (slab_rename_degree (slabBoxDenominator d)).trans slabBoxDenominator_degree
  have h1 := (totalDegree_pow (rename Sum.inl (slabBoxDenominator d) :
    MvPolynomial (BoxSlabCoordinates d) ℝ) 4).trans (Nat.mul_le_mul_left 4 hq)
  have h2 := (totalDegree_pow (slabBoxNormalNumerator p j) 2).trans
    (Nat.mul_le_mul_left 2 (slabBoxNormalNumerator_degree p hp j))
  refine (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) (h2.trans (by omega)))
  simpa only [totalDegree_C, zero_add] using h1.trans (by omega : 4 * (2 * d) ≤ 8 * d + 2)

/-- A squared derivative inequality has degree at most eight times the dimension plus two. -/
theorem slabBoxInequalities_degree (p : Fin d → MvPolynomial (Fin d) ℝ)
    (hp : ∀ i, (p i).totalDegree ≤ 2 * d) (box : TargetSlab d)
    (radial : Fin d → Bool) (face : BoxSlabFace d) (τ : ℝ)
    (k : BoxSlabInequality face) :
    (slabBoxInequalities p box radial face τ k).totalDegree ≤ 8 * d + 2 := by
  have htwo : 2 ≤ 8 * d + 2 := by omega
  rcases k with i | (i | (⟨i, upper⟩ | j))
  · exact (slab_coordinate_degree (.inl i : BoxSlabCoordinates d) (radial i)).trans htwo
  · exact (slab_one_sub_square_degree (.inr (.inl i) : BoxSlabCoordinates d)).trans htwo
  · exact (slab_bin_degree (.inr (.inr i) : BoxSlabCoordinates d)
      (box.lower i) (box.upper i) upper).trans htwo
  · exact slab_normal_bound_degree p hp j.val ((d : ℝ) * τ ^ 2)

/-- The three original coordinate arrays and all slack variables need at most eight coordinates
per box dimension. -/
theorem boxSlab_variableCount (face : BoxSlabFace d) :
    Fintype.card (BoxSlabCoordinates d ⊕ BoxSlabInequality face) ≤ 8 * d := by
  classical
  have h := Fintype.card_subtype_le (fun _ : Fin d => face = none)
  simp only [BoxSlabCoordinates, BoxSlabInequality, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool] at *
  omega

end Sandwich
