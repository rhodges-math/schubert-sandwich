import SchubertSandwich.AlgebraicAlgorithms.Algebra.Geometric.GuessFrame
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.CorrectionWord

/-! # Exact signed division in a known positive divisor range -/

namespace RelativizedClasses

open PolynomialSystems

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The fixed-scale division circuit connects the reciprocal numerator to
the two exact signed comparisons. -/
abbrev fixedScaleDivisionSchedule (q scale width : ℕ) : LayerSchedule :=
  (divisionGuessFrame q scale (width + 1)).routeInto (correctionSchedule q) AddressedGate.copy

/-- The scale determines the intermediate width needed for both comparisons. -/
def fixedScaleDivisionCapacity (scale width : ℕ) : ℕ :=
  width + (width + 1) + scale * (width + 1) + 3

/-- The circuit computes the signed floor quotient when the divisor lies in
the upper half of the selected scale interval. -/
theorem fixedScaleDivisionSchedule_eval {q scale width : ℕ}
    (hwidth : fixedScaleDivisionCapacity scale width < 2 ^ q) (a b : ℤ)
    (hb : 0 < b) (hlow : (2 : ℝ) ^ scale / 2 ≤ b) (hhigh : (b : ℝ) ≤ 2 ^ scale)
    (ha : |(a : ℝ)| ≤ (2 : ℝ) ^ width) (i : Fin (2 ^ q)) :
    (fixedScaleDivisionSchedule q scale width).circuit.eval
      (carryInputs (modularBit (a : Word q)) (modularBit (b : Word q))) i =
        modularBit ((a / b : ℤ) : Word q) i := by
  let n := 2 ^ q
  let K := width + 1
  let S := divisionGuessFrame q scale K
  let T := correctionSchedule q
  let G := geometricQuotientGuess a b scale K
  let X : Word q := a
  let Y : Word q := b
  let args := carryInputs (modularBit X) (modularBit Y)
  change width + K + scale * K + 3 < n at hwidth
  have hK : K ≤ n := by omega
  have hfit : signedWordFits n (geometricQuotientNumerator a b scale K) := by
    apply signedWordFits_of_abs_le (bound := width + K + scale * K) (by omega)
    exact_mod_cast geometricQuotientNumerator_abs_le a b scale K width hb.le hhigh ha
  have hf₁ : signedWordFits n (a - G * b) := by
    apply signedWordFits_of_abs_le hwidth
    have h := geometricCorrectionDifference_abs_le a b scale K width (by dsimp [K]; omega)
      hb.le hhigh ha (offset := 0) (by norm_num)
    simpa only [add_zero] using h
  have hf₂ : signedWordFits n (a - (G + 1) * b) := by
    apply signedWordFits_of_abs_le hwidth
    exact geometricCorrectionDifference_abs_le a b scale K width (by dsimp [K]; omega)
      hb.le hhigh ha (offset := 1) (by norm_num)
  obtain ⟨hG, hargs⟩ := divisionGuessFrame_contents hK a b hfit
  have hroute : (fun j : Fin T.literalCount => (AddressedGate.copy j.val).eval (S.contents
    args S.depth)) =
      correctionInputs (G : Word q) X Y := by
    funext j
    have hj : j.val < 3 * n := j.isLt
    unfold correctionInputs AddressedGate.eval
    by_cases hj' : j.val < n
    · rw [dite_eq_left (show j.val < 2 ^ q from hj')]
      exact hG ⟨j.val, hj'⟩
    · have hj'' : j.val - n < 2 * n := by omega
      rw [dite_eq_right (show ¬ j.val < 2 ^ q from hj')]
      have he : n + (j.val - n) = j.val := by omega
      exact (congrArg (S.contents args S.depth) he).symm.trans
        (hargs ⟨j.val - n, hj''⟩)
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
  change T.contents (fun j => (AddressedGate.copy j.val).eval (S.contents args S.depth))
    T.depth i.val = _
  rw [hroute, ← T.eval_eq_contents _ i, correctionSchedule_eval G a b hf₁ hf₂ i]
  exact congrArg (fun z : ℤ => modularBit (z : Word q) i)
    (geometricQuotient_eq a b scale width hb hlow hhigh ha)

end RelativizedClasses
