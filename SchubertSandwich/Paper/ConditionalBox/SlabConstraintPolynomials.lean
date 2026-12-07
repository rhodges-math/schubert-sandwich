import SchubertSandwich.Paper.ConditionalTargetIntervals
import SchubertSandwich.PolynomialSystems.SimpleRoots
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! # Cleared polynomial constraints for a box or a face -/

noncomputable section

namespace Sandwich

open MvPolynomial Set PolynomialSystems
open scoped BigOperators Classical

variable {d : ℕ}

/-- The positive common denominator on the full coordinate box. -/
def slabBoxDenominator (d : ℕ) : MvPolynomial (Fin d) ℝ :=
  ∏ j, (1 + X j ^ 2)

/-- The denominator is strictly positive throughout real coordinate space. -/
theorem slabBoxDenominator_pos (x : Fin d → ℝ) :
    0 < aeval x (slabBoxDenominator d) := by
  simp only [slabBoxDenominator, map_prod, map_add, map_one, map_pow, aeval_X]
  exact Finset.prod_pos fun _ _ => by positivity

/-- The rational evaluation represented by its numerator polynomials. -/
def slabBoxRationalMap (p : Fin d → MvPolynomial (Fin d) ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i => aeval x (p i) / aeval x (slabBoxDenominator d)

/-- Quotient rule numerator for one entry of the box derivative. -/
def slabBoxPartialNumerator (p : Fin d → MvPolynomial (Fin d) ℝ) (i j : Fin d) :
    MvPolynomial (Fin d) ℝ :=
  pderiv j (p i) * slabBoxDenominator d - p i * pderiv j (slabBoxDenominator d)

/-- Original coordinates in the order chart point, interval coordinate and normal vector. -/
abbrev BoxSlabCoordinates (d : ℕ) := Fin d ⊕ (Fin d ⊕ Fin d)

/-- A whole box, or a chosen coordinate fixed at zero or one. -/
abbrev BoxSlabFace (d : ℕ) := Option (Fin d × Bool)

/-- Equality indices for the off-pivot interval coordinates, the normal normalization,
the radial face coordinate, and the derivative along the radial face. -/
abbrev BoxSlabEquality (pivot : Fin d) (face : BoxSlabFace d) :=
  {i : Fin d // i ≠ pivot} ⊕
    (Unit ⊕ ({r : Fin d × Bool // r ∈ face} ⊕ {j : Fin d // ∃ r ∈ face, j ≠ r.1}))

/-- Inequality indices for chart coordinates, interval coordinates, bin endpoints and
the full-box derivative entries. -/
abbrev BoxSlabInequality (face : BoxSlabFace d) :=
  Fin d ⊕ (Fin d ⊕ ((Fin d × Bool) ⊕ {_j : Fin d // face = none}))

/-- The numerator of the normal row action at one coordinate direction. -/
def slabBoxNormalNumerator (p : Fin d → MvPolynomial (Fin d) ℝ) (j : Fin d) :
    MvPolynomial (BoxSlabCoordinates d) ℝ :=
  ∑ i, X (.inr (.inr i)) * rename Sum.inl (slabBoxPartialNumerator p i j)

/-- The cleared interval equations, normal normalization, and the conditions on a face. -/
def slabBoxEqualities (p : Fin d → MvPolynomial (Fin d) ℝ)
    (box : TargetSlab d) (face : BoxSlabFace d) :
    BoxSlabEquality box.pivot face → MvPolynomial (BoxSlabCoordinates d) ℝ
  | .inl i =>
      rename Sum.inl (p i.val) -
        (C (box.center i.val) + C (box.halfWidth i.val) * X (.inr (.inl i.val))) *
          rename Sum.inl (slabBoxDenominator d)
  | .inr (.inl _) => ∏ i : Fin d, (1 - X (.inr (.inr i)) ^ 2)
  | .inr (.inr (.inl r)) => X (.inl r.val.1) - if r.val.2 then 1 else 0
  | .inr (.inr (.inr j)) => slabBoxNormalNumerator p j.val

/-- The cleared coordinate and squared normal inequalities for the box or face. -/
def slabBoxInequalities (p : Fin d → MvPolynomial (Fin d) ℝ) (box : TargetSlab d)
    (radial : Fin d → Bool) (face : BoxSlabFace d) (τ : ℝ) :
    BoxSlabInequality face → MvPolynomial (BoxSlabCoordinates d) ℝ
  | .inl i => if radial i then X (.inl i) * (1 - X (.inl i)) else 1 - X (.inl i) ^ 2
  | .inr (.inl i) => 1 - X (.inr (.inl i)) ^ 2
  | .inr (.inr (.inl (i, upper))) => if upper
      then C (box.upper i ^ 2) - X (.inr (.inr i)) ^ 2
      else X (.inr (.inr i)) ^ 2 - C (box.lower i ^ 2)
  | .inr (.inr (.inr j)) =>
      C ((d : ℝ) * τ ^ 2) * (rename Sum.inl (slabBoxDenominator d)) ^ 4 -
        (slabBoxNormalNumerator p j.val) ^ 2

end Sandwich
