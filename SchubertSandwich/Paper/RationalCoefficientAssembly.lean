import SchubertSandwich.CubeCovers.RationalAffine
import SchubertSandwich.CompactIncidence.TargetCoordinates
import SchubertSandwich.CompactIncidence.CoordinateNorms
import SchubertSandwich.CompactIncidence.BranchTrace

/-!
# Rational coefficients from matrix-entry approximations

The target uses a diagonal imaginary part, an average of two imaginary parts below the
diagonal, and a real-part difference above it. These formulas preserve a uniform entry error.
-/

noncomputable section

namespace Sandwich

open CompactIncidence CubeCovers

/-- Rational coordinates of an approximate imaginary Hermitian part. -/
def rationalHermitianCoords {n : ℕ} (re im : Matrix (Fin n) (Fin n) ℚ) :
    Matrix (Fin n) (Fin n) ℚ := fun i j =>
  if i = j then im i i else if j < i then (im i j + im j i) / 2
  else (re i j - re j i) / 2

/-- Casting the rational coordinate formula gives the same real affine expression. -/
theorem rationalHermitianCoords_cast {n : ℕ} (re im : Matrix (Fin n) (Fin n) ℚ)
    (i j : Fin n) :
    (rationalHermitianCoords re im i j : ℝ) =
      if i = j then (im i i : ℝ) else if j < i then ((im i j : ℝ) + (im j i : ℝ)) / 2
      else ((re i j : ℝ) - (re j i : ℝ)) / 2 := by
  unfold rationalHermitianCoords
  split_ifs <;> push_cast <;> rfl

/-- The exact target coordinate is the corresponding affine expression in complex entries. -/
theorem imaginaryHermitian_coords_formula {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin n) :
    hermitianCoords (imaginaryHermitian G) i j =
      if i = j then (G i i).im else if j < i then ((G i j).im + (G j i).im) / 2
      else ((G i j).re - (G j i).re) / 2 := by
  unfold hermitianCoords
  split_ifs
  all_goals simp only [imaginaryHermitian_re, imaginaryHermitian_im]
  all_goals ring

/-- Each rational target coordinate inherits the maximum scalar entry error. -/
theorem rationalHermitianCoords_error {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    (re im : Matrix (Fin n) (Fin n) ℚ) (ε : ℝ)
    (hre : ∀ i j, |(re i j : ℝ) - (G i j).re| ≤ ε)
    (him : ∀ i j, |(im i j : ℝ) - (G i j).im| ≤ ε) (i j : Fin n) :
    |(rationalHermitianCoords re im i j : ℝ) -
      hermitianCoords (imaginaryHermitian G) i j| ≤ ε := by
  rw [rationalHermitianCoords_cast, imaginaryHermitian_coords_formula]
  by_cases hij : i = j
  · simp only [hij, ite_true]
    exact him j j
  · by_cases hji : j < i
    · simp only [hij, hji, ite_false, ite_true]
      have h := (abs_add_le ((im i j : ℝ) - (G i j).im)
        ((im j i : ℝ) - (G j i).im)).trans (add_le_add (him i j) (him j i))
      have heq : ((im i j : ℝ) + (im j i : ℝ)) / 2 -
          ((G i j).im + (G j i).im) / 2 =
          (((im i j : ℝ) - (G i j).im) + ((im j i : ℝ) - (G j i).im)) / 2 := by ring
      rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    · simp only [hij, hji, ite_false]
      have h := (abs_sub ((re i j : ℝ) - (G i j).re)
        ((re j i : ℝ) - (G j i).re)).trans (add_le_add (hre i j) (hre j i))
      have heq : ((re i j : ℝ) - (re j i : ℝ)) / 2 -
          ((G i j).re - (G j i).re) / 2 =
          (((re i j : ℝ) - (G i j).re) - ((re j i : ℝ) - (G j i).re)) / 2 := by ring
      rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith

/-- Pack both rational target coordinate arrays in the canonical row-major target order. -/
def rationalTargetCoords {n : ℕ} (re im : Fin 2 → Matrix (Fin n) (Fin n) ℚ) :
    Fin (2 * (n * n)) → ℚ := fun a =>
  let p := (targetIndexEquiv n).symm a
  rationalHermitianCoords (re p.1) (im p.1) p.2.1 p.2.2

/-- Packing preserves the uniform entry error in the target's coordinate supremum norm. -/
theorem rationalTargetCoords_error {n : ℕ}
    (G : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ)
    (re im : Fin 2 → Matrix (Fin n) (Fin n) ℚ) (ε : ℝ) (hε : 0 ≤ ε)
    (hre : ∀ b i j, |(re b i j : ℝ) - ((if b = 0 then G.1 else G.2) i j).re| ≤ ε)
    (him : ∀ b i j, |(im b i j : ℝ) - ((if b = 0 then G.1 else G.2) i j).im| ≤ ε) :
    ‖(fun a => (rationalTargetCoords re im a : ℝ)) - targetCoords G‖ ≤ ε := by
  apply (pi_norm_le_iff_of_nonneg hε).2
  intro a
  let p := (targetIndexEquiv n).symm a
  change |(rationalHermitianCoords (re p.1) (im p.1) p.2.1 p.2.2 : ℝ) -
    hermitianCoords (imaginaryHermitian (if p.1 = 0 then G.1 else G.2)) p.2.1 p.2.2| ≤ ε
  exact rationalHermitianCoords_error _ _ _ ε (hre p.1) (him p.1) _ _

/-- The rational trace expression for the branch marker. -/
def rationalTraceMarker {n : ℕ} (re : Fin 2 → Matrix (Fin n) (Fin n) ℚ) : ℚ :=
  4 * n - 2 * ∑ i, re 0 i i - 2 * ∑ i, re 1 i i

/-- The affine marker expression in the real traces of the two matrices. -/
def matrixTraceMarker {n : ℕ}
    (G : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  4 * n - 2 * (Matrix.trace G.1).re - 2 * (Matrix.trace G.2).re

private theorem rationalTrace_error {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    (re : Matrix (Fin n) (Fin n) ℚ) (ε : ℝ)
    (hre : ∀ i j, |(re i j : ℝ) - (G i j).re| ≤ ε) :
    |((∑ i, re i i : ℚ) : ℝ) - (Matrix.trace G).re| ≤ (n : ℝ) * ε := by
  have heq : ((∑ i, re i i : ℚ) : ℝ) - (Matrix.trace G).re =
      ∑ i, ((re i i : ℝ) - (G i i).re) := by
    simp [Matrix.trace, Finset.sum_sub_distrib]
  rw [heq]
  calc
    _ ≤ ∑ i, |(re i i : ℝ) - (G i i).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, ε := Finset.sum_le_sum fun i _ => hre i i
    _ = _ := by simp

/-- An exact common affine constant cancels, and the two traces amplify entry error by `4n`. -/
theorem rationalTraceCombination_error {n : ℕ} (C : ℚ)
    (G : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ)
    (re : Fin 2 → Matrix (Fin n) (Fin n) ℚ) (ε : ℝ)
    (hre : ∀ b i j, |(re b i j : ℝ) - ((if b = 0 then G.1 else G.2) i j).re| ≤ ε) :
    |((C - 2 * ∑ i, re 0 i i - 2 * ∑ i, re 1 i i : ℚ) : ℝ) -
      ((C : ℝ) - 2 * realTraceCLM G.1 - 2 * realTraceCLM G.2)| ≤ 4 * n * ε := by
  have h₀ := rationalTrace_error G.1 (re 0) ε (by simpa using hre 0)
  have h₁ := rationalTrace_error G.2 (re 1) ε (by simpa using hre 1)
  have heq : ((C - 2 * ∑ i, re 0 i i - 2 * ∑ i, re 1 i i : ℚ) : ℝ) -
      ((C : ℝ) - 2 * realTraceCLM G.1 - 2 * realTraceCLM G.2) =
      -2 * (((∑ i, re 0 i i : ℚ) : ℝ) - (Matrix.trace G.1).re) -
        2 * (((∑ i, re 1 i i : ℚ) : ℝ) - (Matrix.trace G.2).re) := by
    simp only [realTraceCLM_apply]
    push_cast
    ring
  rw [heq]
  have h := abs_sub
    (-2 * (((∑ i, re 0 i i : ℚ) : ℝ) - (Matrix.trace G.1).re))
    (2 * (((∑ i, re 1 i i : ℚ) : ℝ) - (Matrix.trace G.2).re))
  simp only [abs_mul, abs_neg, show |(2 : ℝ)| = 2 by norm_num] at h
  nlinarith

/-- The value-marker specialization has the same uniform `4n` trace error bound. -/
theorem rationalTraceMarker_error {n : ℕ}
    (G : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ)
    (re : Fin 2 → Matrix (Fin n) (Fin n) ℚ) (ε : ℝ)
    (hre : ∀ b i j, |(re b i j : ℝ) - ((if b = 0 then G.1 else G.2) i j).re| ≤ ε) :
    |(rationalTraceMarker re : ℝ) - matrixTraceMarker G| ≤ 4 * n * ε := by
  simpa [rationalTraceMarker, matrixTraceMarker, realTraceCLM_apply] using
    rationalTraceCombination_error (4 * n : ℚ) G re ε hre

/-- Assemble the value, Jacobian columns and marker into the canonical coefficient record. -/
def rationalCoefficientData {n : ℕ}
    (valueRe valueIm : Fin 2 → Matrix (Fin n) (Fin n) ℚ)
    (firstRe firstIm : Fin (2 * (n * n)) → Fin 2 → Matrix (Fin n) (Fin n) ℚ) :
    RationalAffineData (2 * (n * n)) where
  value := rationalTargetCoords valueRe valueIm
  linear i j := rationalTargetCoords (firstRe j) (firstIm j) i
  marker := rationalTraceMarker valueRe

/-- Each interpreted Jacobian column is exactly the assembled rational target column. -/
theorem rationalCoefficientData.linear_single {n : ℕ}
    (valueRe valueIm : Fin 2 → Matrix (Fin n) (Fin n) ℚ)
    (firstRe firstIm : Fin (2 * (n * n)) → Fin 2 → Matrix (Fin n) (Fin n) ℚ)
    (j : Fin (2 * (n * n))) :
    (rationalCoefficientData valueRe valueIm firstRe firstIm).realLinear
      (Pi.single j 1 : Fin (2 * (n * n)) → ℝ) =
        fun i => (rationalTargetCoords (firstRe j) (firstIm j) i : ℝ) := by
  ext i
  rw [RationalAffineData.realLinear_apply]
  simp [rationalCoefficientData, Pi.single_apply]

end Sandwich
