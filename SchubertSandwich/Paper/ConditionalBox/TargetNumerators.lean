import SchubertSandwich.Paper.ConditionalBox.MatrixNumerator
import SchubertSandwich.Paper.ConditionalBox.SlabConstraintPolynomials
import SchubertSandwich.CompactIncidence.CoordinateNumerators

/-! # Taking the real target coordinates of a cleared matrix pair -/

noncomputable section

namespace Sandwich

open MvPolynomial CompactIncidence

local notation "d[" n "]" => (2 * (n * n))

variable {n : ℕ} {M N : (Fin d[n] → ℝ) → Matrix (Fin n) (Fin n) ℂ}

/-- Choose a cleared real coordinate from one of the two Hermitian matrix parts. -/
def boxTargetNumerators
    (A : BoxMatrixNumerator (Finset.univ : Finset (Fin d[n])) M)
    (B : BoxMatrixNumerator (Finset.univ : Finset (Fin d[n])) N)
    (i : Fin d[n]) : MvPolynomial (Fin d[n]) ℝ :=
  targetPolynomials (A.entries, B.entries) i

/-- The numerator bound accounts for at most two degrees per chart coordinate. -/
theorem boxTargetNumerators_degree
    (A : BoxMatrixNumerator (Finset.univ : Finset (Fin d[n])) M)
    (B : BoxMatrixNumerator (Finset.univ : Finset (Fin d[n])) N) (i : Fin d[n]) :
    (boxTargetNumerators A B i).totalDegree ≤ 2 * d[n] := by
  have h := targetPolynomials_totalDegree (A.entries, B.entries) (2 * (Finset.univ : Finset
    (Fin d[n])).card) (fun i j => ⟨A.degree_le i j, B.degree_le i j⟩) i
  simpa only [boxTargetNumerators, Finset.card_univ, Fintype.card_fin] using h

private theorem boxSlabDenominator_eval {d : ℕ} (x : Fin d → ℝ) :
    aeval x (slabBoxDenominator d) = slabDenominatorValue Finset.univ x := by
  simp only [slabBoxDenominator, slabDenominatorValue, map_prod, map_add, map_one, map_pow, aeval_X]

/-- The same denominator on both matrix numerators clears every real target coordinate. -/
theorem boxTargetNumerators_map
    (A : BoxMatrixNumerator (Finset.univ : Finset (Fin d[n])) M)
    (B : BoxMatrixNumerator (Finset.univ : Finset (Fin d[n])) N) :
    slabBoxRationalMap (boxTargetNumerators A B) = fun x => targetCoords (M x, N x) := by
  funext x i
  have h := aeval_targetPolynomials (A.entries, B.entries) x
  have hA : A.entries.map (aeval (fun j => (x j : ℂ))) =
      slabDenominatorValue Finset.univ x • M x := A.eval_entries x
  have hB : B.entries.map (aeval (fun j => (x j : ℂ))) =
      slabDenominatorValue Finset.univ x • N x := B.eval_entries x
  rw [hA, hB, show _ = _ from targetCoords_real_smul
    (slabDenominatorValue Finset.univ x) (M x, N x)] at h
  have hi := congrFun h i
  apply (div_eq_iff (slabBoxDenominator_pos x).ne').mpr
  change aeval x (targetPolynomials (A.entries, B.entries) i) = _
  rw [hi, boxSlabDenominator_eval, Pi.smul_apply, smul_eq_mul, mul_comm]

end Sandwich
