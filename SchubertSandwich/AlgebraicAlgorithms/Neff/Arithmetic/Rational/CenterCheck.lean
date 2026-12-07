import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction.RationalList
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Rational.BoundaryCheck
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Splitting.ComplexClearance

/-! # Exact clearance for a rational candidate center -/

namespace PolynomialSystems

open Complex Polynomial
open scoped Polynomial

/-- Test whether the closed real segment around the candidate center is root-free. -/
noncomputable def rationalCenterClear (p : ℚ[X]) (x clearance : ℚ) : Bool :=
  rationalLineAvoidsRoots (p.map (algebraMap ℚ GaussianRational))
    ⟨x - clearance, 0⟩ ⟨x + clearance, 0⟩

private theorem rationalClearancePoint (x clearance : ℚ) (t : ℝ) :
    contourPoint (GaussianRational.toComplex ⟨x - clearance, 0⟩)
      (GaussianRational.toComplex ⟨x + clearance, 0⟩) t =
      (↑((x : ℝ) - (clearance : ℝ) + t * (2 * (clearance : ℝ))) : ℂ) := by
  have ha : GaussianRational.toComplex ⟨x - clearance, 0⟩ =
      (↑((x : ℝ) - (clearance : ℝ)) : ℂ) := by
    apply Complex.ext <;> simp
  have hb : GaussianRational.toComplex ⟨x + clearance, 0⟩ =
      (↑((x : ℝ) + (clearance : ℝ)) : ℂ) := by
    apply Complex.ext <;> simp
  rw [ha, hb, contourPoint, ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  congr 1
  ring

/-- The exact segment test is equivalent to the strict real-root clearance. -/
theorem rationalCenterClear_spec (p : ℚ[X]) {x δ : ℚ} (hδ : 0 < (δ : ℝ))
    (hsep : ((p.map (Rat.castHom ℝ)).map Complex.ofRealHom).Separable) :
    rationalCenterClear p x δ = true ↔
      ∀ y : ℝ, (p.map (Rat.castHom ℝ)).eval y = 0 → (δ : ℝ) < |(x : ℝ) - y| := by
  let pR := p.map (Rat.castHom ℝ)
  let q := p.map (algebraMap ℚ GaussianRational)
  let a : GaussianRational := ⟨x - δ, 0⟩
  let b : GaussianRational := ⟨x + δ, 0⟩
  have hab : GaussianRational.toComplex a ≠ GaussianRational.toComplex b := by
    intro h
    have he := congrArg Complex.re h
    simp only [a, b, GaussianRational.toComplex_re, Rat.cast_sub, Rat.cast_add] at he
    linarith
  have hq : (q.map GaussianRational.toComplex).Separable := by
    rwa [gaussianPolynomial_realCast]
  change rationalLineAvoidsRoots q a b = true ↔ _
  rw [rationalLineAvoidsRoots_eq_true_iff q a b hq hab]
  simp only [a, b, rationalClearancePoint, q, gaussianPolynomial_realCast]
  have heval (y : ℝ) : ((p.map (Rat.castHom ℝ)).map Complex.ofRealHom).eval (y : ℂ) = 0 ↔
      (p.map (Rat.castHom ℝ)).eval y = 0 := by
    change (pR.map Complex.ofRealHom).eval (Complex.ofRealHom y) = 0 ↔ pR.eval y = 0
    rw [Polynomial.eval_map_apply, ← map_zero Complex.ofRealHom, Complex.ofRealHom.injective.eq_iff]
  simp only [ne_eq, heval]
  constructor
  · intro h y hy
    by_contra! hb
    have hbox := abs_le.mp hb
    let t := (y - ((x : ℝ) - δ)) / (2 * (δ : ℝ))
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (by linarith [hbox.2]) (by positivity), ?_⟩
      exact (div_le_one (by positivity)).mpr (by linarith [hbox.1])
    have hit : (x : ℝ) - δ + t * (2 * (δ : ℝ)) = y := by
      dsimp [t]
      rw [div_mul_cancel₀ _ (by positivity)]
      ring
    exact h t ht (hit.symm ▸ hy)
  · intro h t ht hz
    have hf := h _ hz
    apply (not_lt_of_ge (abs_le.mpr ⟨?_, ?_⟩)) hf
    · nlinarith [mul_le_mul_of_nonneg_right ht.2 (by positivity : 0 ≤ (δ : ℝ))]
    · nlinarith [mul_nonneg ht.1 hδ.le]

end PolynomialSystems
