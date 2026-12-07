import SchubertSandwich.RealAlgebraicSets.Elimination.BlockSignInvariant

/-! # Boolean formulas depend only on the signs of their stored polynomials -/

namespace PolynomialSystems

open MvPolynomial Set

private theorem real_eq_zero_iff_of_sign_eq {x y : ℝ} (h : SignType.sign x = SignType.sign y) :
    x = 0 ↔ y = 0 := by
  calc
    x = 0 ↔ SignType.sign x = 0 := sign_eq_zero_iff.symm
    _ ↔ SignType.sign y = 0 := by rw [h]
    _ ↔ y = 0 := sign_eq_zero_iff

/-- The truth of an atomic sign test depends only on the sign of its value. -/
theorem SignTest.holds_iff_of_sign_eq (r : SignTest) {x y : ℝ}
    (h : SignType.sign x = SignType.sign y) : r.holds x ↔ r.holds y := by
  cases r with
  | lt =>
    change x < 0 ↔ y < 0
    rw [← sign_eq_neg_one_iff, ← sign_eq_neg_one_iff, h]
  | le =>
    change x ≤ 0 ↔ y ≤ 0
    rw [← not_lt, ← not_lt, ← sign_eq_one_iff, ← sign_eq_one_iff, h]
  | eq => exact real_eq_zero_iff_of_sign_eq h
  | ne => exact not_congr (real_eq_zero_iff_of_sign_eq h)
  | ge =>
    change 0 ≤ x ↔ 0 ≤ y
    rw [← not_lt, ← not_lt, ← sign_eq_neg_one_iff, ← sign_eq_neg_one_iff, h]
  | gt =>
    change 0 < x ↔ 0 < y
    rw [← sign_eq_one_iff, ← sign_eq_one_iff, h]

/-- Pointwise equivalence of atoms preserves the truth of the Boolean formula. -/
theorem SignFormula.holds_congr {m : ℕ} (f : SignFormula m) {u v : Fin m → Prop}
    (h : ∀ i, u i ↔ v i) : f.holds u ↔ f.holds v := by
  induction f with
  | truth b => rfl
  | atom i => exact h i
  | neg g hg => exact not_congr hg
  | conj l r hl hr => exact and_congr hl hr
  | disj l r hl hr => exact or_congr hl hr

/-- The quantifier-free matrix of the prenex input is constant on each of the
sign components of its input polynomial family. -/
theorem inputMatrix_constantOnSignComponents {m n : ℕ}
    (p : Fin m → MvPolynomial (Fin n) ℤ) (r : Fin m → SignTest) (f : SignFormula m) :
    ConstantOnSignComponents (fun i x => eval₂ (Int.castRingHom ℝ) x (p i))
      (fun x => f.holds (fun i => (r i).holds (eval₂ (Int.castRingHom ℝ) x (p i)))) := by
  intro x y hy
  apply f.holds_congr
  intro i
  apply (r i).holds_iff_of_sign_eq
  exact ((connectedComponentIn_subset _ _ hy) i).symm

end PolynomialSystems
