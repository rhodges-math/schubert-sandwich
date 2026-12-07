
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Rational.RoundedCandidates
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Splitting.SplittingList
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Arithmetic.QuotientList

/-! # A rational implementation of the finite list of splitting candidates -/

namespace PolynomialSystems

open Complex Polynomial Finset
open scoped Polynomial BigOperators

private abbrev rationalAsGaussian : ℚ →+* GaussianRational := algebraMap ℚ GaussianRational

/-- Casting a rational polynomial through the Gaussian rationals gives its real complexification. -/
theorem gaussianPolynomial_realCast (p : ℚ[X]) :
    (p.map rationalAsGaussian).map GaussianRational.toComplex =
      (p.map (Rat.castHom ℝ)).map Complex.ofRealHom := by
  rw [Polynomial.map_map, Polynomial.map_map]
  congr 1
  ext r
  change GaussianRational.toComplex (rationalAsGaussian r) = Complex.ofRealHom (↑r : ℝ)
  apply Complex.ext <;> simp [rationalAsGaussian]

private theorem shiftedGaussianPolynomial_map (p : ℚ[X]) (y : ℚ) :
    ((p.map rationalAsGaussian).comp (X + C (⟨0, y⟩ : GaussianRational))).map
      GaussianRational.toComplex =
      horizontalShiftPolynomial ((p.map (Rat.castHom ℝ)).map Complex.ofRealHom) y := by
  have h : GaussianRational.toComplex (⟨0, y⟩ : GaussianRational) =
      (↑(y : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  simp only [horizontalShiftPolynomial, Polynomial.map_comp, gaussianPolynomial_realCast,
    Polynomial.map_add, map_X, map_C, h]

/-- The exact shifted quotient candidates are formed in the rational coefficient field. -/
noncomputable def rationalDyadicShiftQuotientCandidates (p : ℚ[X]) (exponent : ℤ) : List ℚ :=
  let q := (p.map rationalAsGaussian).comp (X + C (⟨0, (2 : ℚ) ^ exponent⟩ : GaussianRational))
  determinantLinearQuotientRoots (rationalComponentPolynomial q false) (rationalComponentPolynomial
    q true)

/-- Casting the rational quotient candidates gives precisely the analytic ones. -/
theorem ratDyadicShiftQuotientCandidates_map (p : ℚ[X]) (exponent : ℤ) :
    (rationalDyadicShiftQuotientCandidates p exponent).map (fun t : ℚ => (t : ℝ)) =
      dyadicShiftQuotientCandidates ((p.map (Rat.castHom ℝ)).map Complex.ofRealHom) exponent := by
  dsimp only [rationalDyadicShiftQuotientCandidates, dyadicShiftQuotientCandidates]
  change (determinantLinearQuotientRoots _ _).map (Rat.castHom ℝ) = _
  rw [← determinantLinearQuotientRoots_map, rationalComponentPolynomial_map,
    rationalComponentPolynomial_map, shiftedGaussianPolynomial_map]
  simp only [Rat.cast_zpow, Rat.cast_ofNat]

/-- A rational list containing the signed mean and the normalized quotient candidates. -/
noncomputable def rationalNeffSplittingCandidates (p : ℚ[X]) (first last : ℤ) (cap clearance : ℚ) :
    List ℚ :=
  rationalRoundedSplittingCandidates p (-p.nextCoeff / p.natDegree) 0 cap clearance ++
    (List.range (last - first + 1).toNat).flatMap fun (j : ℕ) =>
      let exponent := first + Int.ofNat j
      (rationalDyadicShiftQuotientCandidates p exponent).flatMap fun r =>
        rationalRoundedSplittingCandidates p r ((p.natDegree : ℚ) * (2 : ℚ) ^ exponent) cap
          clearance

/-- The full finite list embeds faithfully, including the clipping and sign moves. -/
theorem rationalNeffSplittingCandidates_map (p : ℚ[X]) (first last : ℤ) (cap clearance : ℚ) :
    (rationalNeffSplittingCandidates p first last cap clearance).map (fun t : ℚ => (t : ℝ)) =
      neffSplittingCandidates (p.map (Rat.castHom ℝ)) first last cap clearance := by
  let pR := p.map (Rat.castHom ℝ)
  let q := pR.map Complex.ofRealHom
  have hdegree : q.natDegree = p.natDegree := by
    dsimp [q, pR]
    rw [natDegree_map_eq_of_injective Complex.ofReal_injective,
      natDegree_map_eq_of_injective (Rat.castHom ℝ).injective]
  have hmean : -q.nextCoeff.re / q.natDegree = (↑(-p.nextCoeff / p.natDegree : ℚ) : ℝ) := by
    dsimp only [q, pR]
    rw [nextCoeff_map_eq, nextCoeff_map_eq]
    change -(p.nextCoeff : ℝ) / (q.natDegree : ℝ) = _
    rw [hdegree]
    push_cast
    rfl
  dsimp only [rationalNeffSplittingCandidates, neffSplittingCandidates]
  rw [List.map_append, rationalRoundedSplittingCandidates_map, hmean]
  simp only [Rat.cast_zero]
  congr 1
  rw [List.map_flatMap]
  apply congrArg (fun f => (List.range (last - first + 1).toNat).flatMap f)
  funext i
  rw [List.map_flatMap, ← ratDyadicShiftQuotientCandidates_map, List.flatMap_map]
  apply congrArg (fun f => (rationalDyadicShiftQuotientCandidates p (first + Int.ofNat
    i)).flatMap f)
  funext r
  rw [rationalRoundedSplittingCandidates_map, hdegree]
  push_cast
  rfl

end PolynomialSystems
