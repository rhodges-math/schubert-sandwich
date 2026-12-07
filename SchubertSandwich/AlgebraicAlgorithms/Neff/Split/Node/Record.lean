import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Node.Defs

/-! # Node records against the Tests and Factors hypotheses

A node record gives the exact value, numerator degree and word widths required by the Tests and
Factors layers; the Factors output is again a node record; the cone degree is at most the node
degree (`split_step` and `rationalNeffFactor_monic_degree`). -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial

section

variable {n B : ℕ} {rec : GaussianScaledPolynomial} {P : ℚ[X]}

/-- The value of a valid node record is the Gaussian rational image of its reference polynomial. -/
theorem NeffNodeRecord.value_eq (h : NeffNodeRecord n B rec P) :
    rec.value = P.map (algebraMap ℚ GaussianRational) := by
  refine Polynomial.ext fun j => ?_
  rw [GaussianScaledPolynomial.coeff_value, Polynomial.coeff_map]
  apply QuadraticAlgebra.ext
  · rw [h.coeff_eq j, QuadraticAlgebra.algebraMap_re]
  · change ((rec.numerator.coeff j).im : ℚ) / rec.denominator = _
    rw [h.imag_zero j, QuadraticAlgebra.algebraMap_im, Int.cast_zero, zero_div]

/-- The encoded numerator degree cannot exceed the degree of the referenced node polynomial. -/
theorem NeffNodeRecord.numerator_natDegree_le (h : NeffNodeRecord n B rec P) :
    rec.numerator.natDegree ≤ P.natDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  have hj' : P.natDegree < j := by exact_mod_cast hj
  apply QuadraticAlgebra.ext
  · exact ((h.coeff_eq_zero_iff j).mp (Polynomial.coeff_eq_zero_of_natDegree_lt hj')).trans rfl
  · exact (h.imag_zero j).trans rfl

/-- A valid node record fits every prefix at any width at least its magnitude bound. -/
theorem NeffNodeRecord.fitsPrefix (h : NeffNodeRecord n B rec P) {w : ℕ} (hw : B ≤ w)
    (count : ℕ) : rec.FitsPrefix count w := by
  have hp : 2 ^ B ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  refine ⟨h.denominator_lt.le.trans hp, fun i _ => ?_⟩
  unfold gaussianNumeratorNorm
  rw [h.imag_zero i, Int.natAbs_zero, Nat.add_zero]
  exact (h.real_lt i).le.trans hp

end

/-- The Factors output is a node record of the factor. -/
theorem neffNodeRecord_of_child {D bound k cb : ℕ} {child : GaussianScaledPolynomial} {F : ℚ[X]}
    (hv : child.value = F.map (algebraMap ℚ GaussianRational))
    (him : ∀ j, (child.numerator.coeff j).im = 0) (hdeg : child.numerator.natDegree ≤ k)
    (hre : ∀ j, (child.numerator.coeff j).re.natAbs < 2 ^ cb) (hden : child.denominator < 2 ^ cb)
    (hk : k ≤ D) (hcb : cb ≤ bound) : NeffNodeRecord D bound child F := by
  have hp : 2 ^ cb ≤ 2 ^ bound := Nat.pow_le_pow_right (by norm_num) hcb
  refine ⟨him, fun j => ?_, hdeg.trans hk, fun j => (hre j).trans_le hp, hden.trans_le hp⟩
  rw [← GaussianScaledPolynomial.coeff_value, hv, Polynomial.coeff_map,
    QuadraticAlgebra.algebraMap_re]

/-- The degree of the computed factor is the root count on the selected side. -/
theorem _root_.PolynomialSystems.NeffPanelBudget.evaluateFactor_natDegree (B : NeffPanelBudget)
    (P : ℚ[X])
    (s : RationalNeffSplit) (side : Bool) :
    (B.evaluateFactor P s side).natDegree =
      B.coneDegree (P.map (algebraMap ℚ GaussianRational)) s side := by
  unfold NeffPanelBudget.evaluateFactor
  exact (rationalNeffFactor_monic_degree _ _ _).2

/-- A successful selection makes the two recursive children the corresponding factors. -/
theorem _root_.PolynomialSystems.NeffRecursionBudget.split_of_select_some (b : NeffRecursionBudget)
    (P : ℚ[X])
    {s : RationalNeffSplit} (h : (b.atDegree P.natDegree).select P = some s) :
    b.split P = ((b.atDegree P.natDegree).evaluateFactor P s false,
      (b.atDegree P.natDegree).evaluateFactor P s true) := by
  unfold NeffRecursionBudget.split NeffPanelBudget.split
  rw [h]

/-- An unsuccessful selection sends the recursive split to two constant unit polynomials. -/
theorem _root_.PolynomialSystems.NeffRecursionBudget.split_of_select_none (b : NeffRecursionBudget)
    (P : ℚ[X])
    (h : (b.atDegree P.natDegree).select P = none) : b.split P = (1, 1) := by
  unfold NeffRecursionBudget.split NeffPanelBudget.split
  rw [h]

/-- The cone degree of a selected split is at most the node degree. -/
theorem _root_.PolynomialSystems.NeffRecursionBudget.coneDegree_le (b : NeffRecursionBudget)
    {radius separation : ℝ}
    (hguard : b.Guard radius separation) {P : ℚ[X]} (hp : b.Valid radius separation P)
    (hdeg : 2 ≤ P.natDegree) {s : RationalNeffSplit}
    (hs : (b.atDegree P.natDegree).select P = some s) (side : Bool) :
    (b.atDegree P.natDegree).coneDegree (P.map (algebraMap ℚ GaussianRational)) s side ≤
      P.natDegree := by
  have h := NeffRecursionBudget.split_step hguard hp hdeg
  dsimp only at h
  rw [b.split_of_select_some P hs] at h
  obtain ⟨_, _, h1, h2, _⟩ := h
  rw [NeffPanelBudget.evaluateFactor_natDegree] at h1 h2
  cases side <;> omega

/-- A polynomial of degree at least two uses the given split in the padded tree. -/
theorem neffPaddedChildren_of_two_le {split : ℚ[X] → ℚ[X] × ℚ[X]} {P : ℚ[X]}
    (h : 2 ≤ P.natDegree) : neffPaddedChildren split P = split P := by
  unfold neffPaddedChildren
  exact ite_eq_right (by omega)

/-- A polynomial of degree at most one is carried to the left child with a unit right child. -/
theorem neffPaddedChildren_of_le_one {split : ℚ[X] → ℚ[X] × ℚ[X]} {P : ℚ[X]}
    (h : P.natDegree ≤ 1) : neffPaddedChildren split P = (P, 1) := by
  unfold neffPaddedChildren
  exact ite_eq_left h

end RelativizedClasses
