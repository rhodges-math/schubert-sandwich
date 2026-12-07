import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction.RationalList
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction.TestSelCandDrop

/-! # Tests selection, candidate bank: the shifted component pair and its quotient slots

For a rational polynomial `P` of degree `d ≥ 1` and a real shift `i · 2 ^ E`, the real component
`U` of `P (X + i 2 ^ E)` has degree `d` (leading coefficient that of `P`) and the imaginary
component `V` has degree `d - 1` (coefficient `d · lead P · 2 ^ E`). The quotient roots are then
read slot by slot from the degree mask. -/

namespace RelativizedClasses

open Polynomial PolynomialSystems
open scoped Polynomial

/-- The shifted Gaussian polynomial `P (X + i 2 ^ E)`. -/
noncomputable def shiftedGaussian (P : ℚ[X]) (E : ℤ) : GaussianRational[X] :=
  (P.map (algebraMap ℚ GaussianRational)).comp (X + C (⟨0, (2 : ℚ) ^ E⟩ : GaussianRational))

/-- Its real component. -/
noncomputable def shiftU (P : ℚ[X]) (E : ℤ) : ℚ[X] :=
  rationalComponentPolynomial (shiftedGaussian P E) false

/-- Its imaginary component. -/
noncomputable def shiftV (P : ℚ[X]) (E : ℤ) : ℚ[X] :=
  rationalComponentPolynomial (shiftedGaussian P E) true

/-- The dyadic shift candidates are the determinant quotient roots of the real and imaginary
components. -/
theorem rationalDyadicShiftQuotientCandidates_eq (P : ℚ[X]) (E : ℤ) :
    rationalDyadicShiftQuotientCandidates P E = determinantLinearQuotientRoots (shiftU P E)
      (shiftV P E) :=
  rfl

private theorem shifted_coeff (P : ℚ[X]) (E : ℤ) (k : ℕ) :
    (shiftedGaussian P E).coeff k =
      (hasseDeriv k (P.map (algebraMap ℚ GaussianRational))).eval ⟨0, (2 : ℚ) ^ E⟩ := by
  rw [shiftedGaussian, ← taylor_apply, taylor_coeff]

private theorem map_coeff_eq_zero {P : ℚ[X]} {k : ℕ} (hk : P.natDegree < k) :
    (P.map (algebraMap ℚ GaussianRational)).coeff k = 0 := by
  rw [coeff_map, coeff_eq_zero_of_natDegree_lt hk, map_zero]

private theorem hasse_eval_of_low {f : GaussianRational[X]} {k : ℕ}
    (hf : ∀ N, 1 < N → f.coeff (N + k) = 0) (a : GaussianRational) :
    (hasseDeriv k f).eval a = f.coeff k + ((1 + k).choose k : GaussianRational) * f.coeff
      (1 + k) * a := by
  have hdeg : (hasseDeriv k f).natDegree < 2 := by
    have : (hasseDeriv k f).natDegree ≤ 1 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [hasseDeriv_coeff, hf N hN, mul_zero]
    omega
  rw [eval_eq_sum_range' hdeg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    hasseDeriv_coeff, hasseDeriv_coeff]
  simp

/-- Coefficients of the shifted polynomial above and at the top. -/
theorem shifted_coeff_high (P : ℚ[X]) (E : ℤ) {k : ℕ} (hk : P.natDegree < k) :
    (shiftedGaussian P E).coeff k = 0 := by
  rw [shifted_coeff, hasse_eval_of_low]
  · rw [map_coeff_eq_zero hk, map_coeff_eq_zero (by omega)]
    simp
  · intro N hN
    exact map_coeff_eq_zero (by omega)

/-- Shifting the variable preserves the leading coefficient of the Gaussian polynomial. -/
theorem shifted_coeff_top (P : ℚ[X]) (E : ℤ) :
    (shiftedGaussian P E).coeff P.natDegree = algebraMap ℚ GaussianRational P.leadingCoeff := by
  rw [shifted_coeff, hasse_eval_of_low]
  · rw [map_coeff_eq_zero (by omega : P.natDegree < 1 + P.natDegree), coeff_map]
    simp only [mul_zero, zero_mul, add_zero]
    rfl
  · intro N hN
    exact map_coeff_eq_zero (by omega)

/-- The next-to-leading Gaussian coefficient receives the shift times the degree and leading
coefficient. -/
theorem shifted_coeff_next (P : ℚ[X]) (E : ℤ) (hd : 1 ≤ P.natDegree) :
    (shiftedGaussian P E).coeff (P.natDegree - 1) =
      algebraMap ℚ GaussianRational (P.coeff (P.natDegree - 1)) +
        (P.natDegree : GaussianRational) * algebraMap ℚ GaussianRational P.leadingCoeff *
          ⟨0, (2 : ℚ) ^ E⟩ := by
  rw [shifted_coeff, hasse_eval_of_low]
  · have e : 1 + (P.natDegree - 1) = P.natDegree := by omega
    rw [e, coeff_map, coeff_map]
    have hc : (P.natDegree.choose (P.natDegree - 1) : GaussianRational) = P.natDegree := by
      rw [Nat.choose_symm_of_eq_add (show P.natDegree = (P.natDegree - 1) + 1 by omega),
        Nat.choose_one_right]
    rw [hc, leadingCoeff]
  · intro N hN
    exact map_coeff_eq_zero (k := N + (P.natDegree - 1)) (by omega)

/-- The real shifted polynomial has the real components of the Gaussian coefficients. -/
theorem shiftU_coeff (P : ℚ[X]) (E : ℤ) (k : ℕ) :
    (shiftU P E).coeff k = ((shiftedGaussian P E).coeff k).re := by
  rw [shiftU, rationalComponentPolynomial_coeff]
  rfl

/-- The imaginary shifted polynomial has the imaginary components of the Gaussian coefficients. -/
theorem shiftV_coeff (P : ℚ[X]) (E : ℤ) (k : ℕ) :
    (shiftV P E).coeff k = ((shiftedGaussian P E).coeff k).im := by
  rw [shiftV, rationalComponentPolynomial_coeff]
  rfl

/-- The real part of the shift preserves the degree of a nonzero polynomial. -/
theorem shiftU_natDegree {P : ℚ[X]} (E : ℤ) (hP : P ≠ 0) : (shiftU P E).natDegree
    = P.natDegree := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [shiftU_coeff, shifted_coeff_high P E hN]
    rfl
  · rw [shiftU_coeff, shifted_coeff_top]
    exact leadingCoeff_ne_zero.mpr hP

/-- The real part of the shift preserves the leading coefficient of a nonzero polynomial. -/
theorem shiftU_leadingCoeff {P : ℚ[X]} (E : ℤ) (hP : P ≠ 0) :
    (shiftU P E).leadingCoeff = P.leadingCoeff := by
  rw [leadingCoeff, shiftU_natDegree E hP, shiftU_coeff, shifted_coeff_top]
  rfl

/-- The imaginary next-to-leading coefficient is the degree times leading coefficient times dyadic
shift. -/
theorem shiftV_coeff_next {P : ℚ[X]} (E : ℤ) (hd : 1 ≤ P.natDegree) :
    (shiftV P E).coeff (P.natDegree - 1) = P.natDegree * P.leadingCoeff * 2 ^ E := by
  rw [shiftV_coeff, shifted_coeff_next P E hd]
  simp [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_natCast,
    QuadraticAlgebra.im_natCast]

/-- The imaginary shifted polynomial has degree one less than a positive-degree input. -/
theorem shiftV_natDegree {P : ℚ[X]} (E : ℤ) (hd : 1 ≤ P.natDegree) :
    (shiftV P E).natDegree = P.natDegree - 1 := by
  have hP : P ≠ 0 := by rintro rfl; simp at hd
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [shiftV_coeff]
    rcases Nat.lt_or_ge P.natDegree N with h | h
    · rw [shifted_coeff_high P E h]
      rfl
    · have hN' : N = P.natDegree := by omega
      rw [hN', shifted_coeff_top]
      rfl
  · rw [shiftV_coeff_next E hd]
    have h1 : (P.natDegree : ℚ) ≠ 0 := by exact_mod_cast (show P.natDegree ≠ 0 by omega)
    exact mul_ne_zero (mul_ne_zero h1 (leadingCoeff_ne_zero.mpr hP)) (zpow_ne_zero _ two_ne_zero)

/-- The imaginary shifted component is nonzero for a positive-degree polynomial. -/
theorem shiftV_ne_zero {P : ℚ[X]} (E : ℤ) (hd : 1 ≤ P.natDegree) : shiftV P E ≠ 0 := by
  have hP : P ≠ 0 := by rintro rfl; simp at hd
  intro h
  have := shiftV_coeff_next E hd
  rw [h, coeff_zero] at this
  have h1 : (P.natDegree : ℚ) ≠ 0 := by exact_mod_cast (show P.natDegree ≠ 0 by omega)
  exact mul_ne_zero (mul_ne_zero h1 (leadingCoeff_ne_zero.mpr hP)) (zpow_ne_zero _ two_ne_zero)
    this.symm

/-- The real shifted component is nonzero for a nonzero polynomial. -/
theorem shiftU_ne_zero {P : ℚ[X]} (E : ℤ) (hP : P ≠ 0) : shiftU P E ≠ 0 := by
  intro h
  have := shiftU_leadingCoeff E hP
  rw [h, leadingCoeff_zero] at this
  exact leadingCoeff_ne_zero.mpr hP this.symm

/-! ## Quotient slots -/

/-- The rows of the degree-mask description. -/
noncomputable def quotientRow (U V : ℚ[X]) (k : ℕ) : ℚ[X] :=
  if k = U.natDegree then normalize U else remainderMonicPolynomial U V k

/-- The quotient root read at degree `j` (between rows `j + 1` and `j`), if both are present. -/
noncomputable def quotientRootAt (U V : ℚ[X]) (j : ℕ) : Option ℚ :=
  if (sturmDegreeMask U V (j + 1) && sturmDegreeMask U V j) = true then
    determinantLinearQuotientRoot (quotientRow U V (j + 1)) (quotientRow U V j)
  else none

private theorem filter_flatMap_toList {α β : Type*} (l : List α) (p : α → Bool) (f : α → Option β) :
    (l.filter p).flatMap (fun a => (f a).toList) = l.filterMap (fun a => if p a = true then f a
      else none) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    by_cases h : p a = true
    · rw [List.filter_cons_of_pos h, List.flatMap_cons, ih, List.filterMap_cons]
      simp only [h, ite_true]
      cases f a <;> rfl
    · rw [List.filter_cons_of_neg h, ih, List.filterMap_cons]
      simp only [h]
      rfl

private theorem range_reverse_eq (d : ℕ) :
    (List.range d).reverse = (List.range d).map (fun t => d - 1 - t) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_reverse, List.getElem_range, List.getElem_map, List.length_range]

/-- The quotient roots, in list order, read slot by slot. -/
theorem determinantLinearQuotientRoots_slots {U V : ℚ[X]} (hU : U ≠ 0) (hV : V ≠ 0)
    (hdeg : V.natDegree < U.natDegree) :
    determinantLinearQuotientRoots U V =
      (List.range U.natDegree).filterMap (fun t => quotientRootAt U V (U.natDegree - 1 - t)) := by
  rw [candQuotientRoots_degreeMask hU hV hdeg]
  rw [filter_flatMap_toList, range_reverse_eq, List.filterMap_map]
  rfl

end RelativizedClasses
