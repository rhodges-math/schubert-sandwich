import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Construction.Seed
import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.RootBudget
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.IntegralLayers

/-! # The prepared squarefree coordinate projection and its compact budget -/

namespace RelativizedClasses

open Polynomial PolynomialSystems

/-- The squarefree factor's integral representative uses a positive common denominator. -/
noncomputable def neffProjectionSplitNumerator (p : Polynomial ℤ) : Polynomial ℤ :=
  let g := integralScaledCoefficients (neffProjectionFactor p) p.leadingCoeff
  if p.leadingCoeff < 0 then -g else g

/-- Scaling the monic split factor by the original leading coefficient magnitude gives an integer
numerator with a coefficient bound. -/
theorem neffProjectionSplitNumerator_spec {p : Polynomial ℤ} (hp : p ≠ 0) (width : ℕ)
    (hWidth : ∀ j, |(p.coeff j : ℝ)| ≤ (2 : ℝ) ^ width) :
    let g := neffProjectionSplitNumerator p
    g.map (Int.castRingHom ℚ) = C (p.leadingCoeff.natAbs : ℚ) * neffProjectionFactor p ∧
      ∀ j, |(g.coeff j : ℝ)| ≤ (2 : ℝ) ^ integerMonicFactorCoefficientBits p.natDegree width := by
  have hi : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have hP : p.map (Int.castRingHom ℚ) ≠ 0 := (Polynomial.map_ne_zero_iff hi).mpr hp
  obtain ⟨hM, hDvd⟩ := monicDetSquarefree_monic_dvd hP
  obtain ⟨g, hg, hG⟩ := exists_integralMonicMultiple_bounded p hp hM hDvd le_rfl
    (hWidth p.natDegree) (fun _ h => integerPolynomial_rootRadius hp hWidth h)
  have hEq := integralScaledCoefficients_eq hg
  change integralScaledCoefficients (neffProjectionFactor p) p.leadingCoeff = g at hEq
  dsimp only [neffProjectionSplitNumerator]
  rw [hEq]
  by_cases h : p.leadingCoeff < 0
  · have hD : (p.leadingCoeff.natAbs : ℚ) = -(p.leadingCoeff : ℚ) := by
      rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos h.le, Int.cast_neg]
    rw [ite_eq_left h, hD, Polynomial.map_neg, hg, map_neg, neg_mul]
    exact ⟨rfl, fun j => by
      simpa only [coeff_neg, Int.cast_neg, abs_neg, integerMonicFactorCoefficientBits] using hG j⟩
  · have hD : (p.leadingCoeff.natAbs : ℚ) = (p.leadingCoeff : ℚ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Int.le_of_not_gt h)]
    rw [ite_eq_right h, hD, hg]
    exact ⟨rfl, hG⟩

/-- Use one extra bit beyond the coefficient-height estimate to make the fit strict. -/
noncomputable def neffProjectionSplitShape (p : Polynomial ℤ) (width precision : ℕ)
    : NeffRealSplitShape :=
  ⟨neffProjectionBudget p width precision, integerMonicFactorCoefficientBits p.natDegree width + 1⟩

/-- The prepared projection reuses the already bounded normalized polynomial. -/
noncomputable def neffProjectionSplitSeed (p : Polynomial ℤ) (hp : p ≠ 0)
    : GaussianScaledPolynomial :=
  neffRealSplitSeed (neffProjectionSplitNumerator p) p.leadingCoeff.natAbs
    (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp)))

/-- The split seed represents the projected factor and satisfies the radius and separation
budget. -/
theorem neffProjectionSplitSeed_spec {p : Polynomial ℤ} (hp : p ≠ 0) (width precision : ℕ)
    (hWidth : ∀ j, |(p.coeff j : ℝ)| ≤ (2 : ℝ) ^ width) :
    let s := neffProjectionSplitShape p width precision
    let x := neffProjectionSplitSeed p hp
    let separation := (1 / 2 : ℝ) ^ integerRootSeparationBits (neffProjectionFactor p).natDegree
      (integerMonicFactorCoefficientBits p.natDegree width)
    s.Fits x ∧ s.polynomial x = neffProjectionFactor p ∧
      s.budget.Guard ((2 : ℝ) ^ (width + 1)) separation ∧
      s.budget.Valid ((2 : ℝ) ^ (width + 1)) separation (s.polynomial x) := by
  intro s x separation
  let g := neffProjectionSplitNumerator p
  let d := p.leadingCoeff.natAbs
  let f := neffProjectionFactor p
  let B := integerMonicFactorCoefficientBits p.natDegree width
  have hd : 0 < d := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp))
  obtain ⟨hScale, hG⟩ := neffProjectionSplitNumerator_spec hp width hWidth
  have hf : s.budget.initialDegree = f.natDegree := rfl
  have hP : p.map (Int.castRingHom ℚ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (show Function.Injective (Int.castRingHom ℚ) from
      Int.cast_injective)).mpr hp
  have hMono : f.Monic := (monicDetSquarefree_monic_dvd hP).1
  have hCF : C (d : ℚ) ≠ 0 := C_ne_zero.mpr (Nat.cast_ne_zero.mpr hd.ne')
  have hDegree := natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective g
  change g.map (Int.castRingHom ℚ) = C (d : ℚ) * f at hScale
  rw [hScale, natDegree_mul hCF hMono.ne_zero, natDegree_C, zero_add] at hDegree
  have hBits : ∀ j, (g.coeff j).natAbs < 2 ^ s.inputBits := by
    intro j
    have h := (hG j).trans_lt (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) (Nat.lt_succ_self B))
    rw [← Int.cast_abs, ← Int.natCast_natAbs] at h
    exact_mod_cast h
  have hDen : d < 2 ^ s.inputBits := by
    have hB : width < s.inputBits := by
      change width < B + 1
      exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
    have h := (hWidth p.natDegree).trans_lt (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hB)
    change |(p.leadingCoeff : ℝ)| < (2 : ℝ) ^ s.inputBits at h
    rw [← Int.cast_abs, ← Int.natCast_natAbs] at h
    exact_mod_cast h
  have hValue : s.polynomial x = f := neffRealSplitSeed_polynomial s g f hd hf.ge hScale
  refine ⟨neffRealSplitSeed_fits s g hd (hDegree.symm.trans hf.symm).le hBits hDen, hValue, ?_, ?_⟩
  · exact neffInputRecursionBudget_guard f.natDegree (width + 1) (integerRootSeparationBits
      f.natDegree B) precision
  · rw [hValue]
    exact neffProjectionFactor_valid hp width precision hWidth

end RelativizedClasses
