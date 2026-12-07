import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Newton.Integers

/-! # Cramer numerators for the rounded Newton coefficients -/

namespace PolynomialSystems

open Matrix Polynomial Finset
open scoped Matrix Polynomial BigOperators

/-- Only the real coordinate of the zeroth Newton equation has a nonzero right side. -/
def newtonIntegerRightSide {degree : ℕ} (moments : Fin (degree + 1) → GaussianFraction)
    (i : Fin ((degree + 1) * 2)) : ℤ :=
  if i.val = 0 then newtonCommonDenominator moments else 0

private theorem newtonIntegerMatrix_apply {degree : ℕ} (a : Fin (degree + 1) → GaussianFraction)
    (row col : Fin (degree + 1)) (r c : Fin 2) :
    newtonIntegerMatrix a (finProdFinEquiv (row, r)) (finProdFinEquiv (col, c)) =
      newtonIntegerEntry a row col r c := by
  simp [newtonIntegerMatrix]

/-- The interleaved integer matrix has no nonzero entries above its diagonal. -/
theorem newtonIntegerMatrix_lower {degree : ℕ} (a : Fin (degree + 1) → GaussianFraction) :
    (newtonIntegerMatrix a).IsLowerTriangular := by
  intro i j hij
  obtain ⟨⟨row, r⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨col, c⟩, rfl⟩ := finProdFinEquiv.surjective j
  change r.val + 2 * row.val < c.val + 2 * col.val at hij
  rw [newtonIntegerMatrix_apply]
  by_cases h : row = col
  · subst col
    have hrc : r ≠ c := fun e => by subst c; omega
    simp [newtonIntegerEntry, hrc]
  · have he : row.val ≠ col.val := fun e => h (Fin.ext e)
    have hr := r.isLt
    have hc := c.isLt
    have hn : ¬ col < row := by change ¬ col.val < row.val; omega
    simp only [newtonIntegerEntry, ite_eq_right h, ite_eq_right hn]

/-- The exact Newton denominator is positive. -/
theorem newtonIntegerMatrix_det_pos {degree : ℕ} (a : Fin (degree + 1) → GaussianFraction) :
    0 < (newtonIntegerMatrix a).det := by
  rw [Matrix.det_of_isLowerTriangular _ (newtonIntegerMatrix_lower a)]
  apply Finset.prod_pos
  intro i _
  obtain ⟨⟨row, r⟩, rfl⟩ := finProdFinEquiv.surjective i
  rw [newtonIntegerMatrix_apply]
  simp only [newtonIntegerEntry, ite_true, Nat.cast_pos]
  exact Nat.mul_pos (lt_of_lt_of_le Nat.one_pos (le_max_left _ _)) (newtonCommonDenominator_pos a)

private theorem newtonIntegerRows_solve {degree : ℕ} (a : Fin (degree + 1) → GaussianFraction) :
    let M := newtonIntegerMatrix a
    let b := newtonIntegerRightSide a
    let v := gaussianInterleavedVector (fun i : Fin (degree+1) =>
      newtonElementary (gaussianMomentStream a) i.val)
    (Int.castRingHom ℚ).mapMatrix M *ᵥ v = (fun i => (b i : ℚ)) := by
  intro M b v
  let G := newtonCoefficientMatrix (gaussianMomentStream a) degree
  let u : Fin (degree + 1) → GaussianRational := fun i => if i.val = 0 then 1 else 0
  let e : Fin (degree + 1) → GaussianRational := fun i => newtonElementary (gaussianMomentStream
    a) i.val
  have hG : G.det = 1 := by
    have htri : G.IsLowerTriangular := by
      intro i j h
      change i < j at h
      change newtonCoefficientMatrix (gaussianMomentStream a) degree i j = 0
      rw [newtonCoefficientMatrix_above _ h.le, ite_eq_right h.ne]
    rw [Matrix.det_of_isLowerTriangular _ htri]
    simp only [G, newtonCoefficientMatrix_above _ le_rfl, ite_true, Finset.prod_const_one]
  have hsolve : G *ᵥ e = u := by
    have he : G.cramer u = e := newtonCoefficientMatrix_cramer (gaussianMomentStream a) degree
    rw [← he, Matrix.mulVec_cramer, hG, one_smul]
  funext i
  obtain ⟨⟨row, r⟩, rfl⟩ := finProdFinEquiv.surjective i
  let idx := finProdFinEquiv (row, r)
  let d : ℚ := (max 1 row.val * newtonCommonDenominator a : ℕ)
  have hfac (j : Fin ((degree+1)*2)) : (M idx j : ℚ) =
      d * gaussianInterleavedMatrix G idx j := by
    obtain ⟨⟨col, c⟩, rfl⟩ := finProdFinEquiv.surjective j
    change ((newtonIntegerMatrix a) _ _ : ℚ) = _
    rw [newtonIntegerMatrix_apply, gaussianInterleavedMatrix_at]
    exact newtonIntegerEntry_cast a row col r c
  change (∑ j, (M idx j : ℚ) * v j) = (b idx : ℚ)
  simp only [hfac, mul_assoc, ← Finset.mul_sum]
  change d * (gaussianInterleavedMatrix G *ᵥ gaussianInterleavedVector e) idx = _
  rw [gaussianInterleaved_mulVec, hsolve]
  change d * gaussianInterleavedVector u (finProdFinEquiv (row, r)) = (b idx : ℚ)
  rw [gaussianInterleavedVector_at]
  have hi : idx.val = r.val + 2 * row.val := rfl
  have hiff : idx.val = 0 ↔ row.val = 0 ∧ r.val = 0 := by omega
  by_cases h0 : row.val = 0
  · have hu : u row = 1 := ite_eq_left h0
    rw [hu]
    by_cases hr : r.val = 0
    · rw [ite_eq_left hr, QuadraticAlgebra.re_one]
      simp [d, b, newtonIntegerRightSide, hiff, h0, hr]
    · rw [ite_eq_right hr, QuadraticAlgebra.im_one]
      simp [b, newtonIntegerRightSide, hiff, hr]
  · have hu : u row = 0 := ite_eq_right h0
    rw [hu]
    by_cases hr : r.val = 0
    · rw [ite_eq_left hr, QuadraticAlgebra.re_zero]
      simp [b, newtonIntegerRightSide, hiff, h0]
    · rw [ite_eq_right hr, QuadraticAlgebra.im_zero]
      simp [b, newtonIntegerRightSide, hiff, h0]

/-- The signed numerator from the integer matrix gives the same Newton coefficient. -/
theorem newtonIntegerCramer_ratio {degree : ℕ} (a : Fin (degree + 1) → GaussianFraction)
    (j : Fin ((degree + 1) * 2)) :
    ((newtonIntegerMatrix a).cramer (newtonIntegerRightSide a) j : ℚ) /
        ((newtonIntegerMatrix a).det : ℚ) =
      gaussianInterleavedVector (fun i : Fin (degree+1) =>
        newtonElementary (gaussianMomentStream a) i.val) j := by
  let f := Int.castRingHom ℚ
  let A := newtonIntegerMatrix a
  let M := f.mapMatrix A
  let b := newtonIntegerRightSide a
  let v := gaussianInterleavedVector (fun i : Fin (degree+1) =>
    newtonElementary (gaussianMomentStream a) i.val)
  let rhs : Fin ((degree+1)*2) → ℚ := fun i => f (b i)
  have hdet : M.det = (A.det : ℚ) := (RingHom.map_det f A).symm
  have hpos : (0 : ℚ) < (A.det : ℚ) := by exact_mod_cast newtonIntegerMatrix_det_pos a
  have hs : M *ᵥ v = rhs := newtonIntegerRows_solve a
  have hnum : M.cramer rhs = M.det • v := by
    apply Matrix.mulVec_injective_of_det_ne_zero (hdet.trans_ne hpos.ne')
    rw [Matrix.mulVec_cramer, Matrix.mulVec_smul, hs]
  have hj := congrFun hnum j
  change M.cramer rhs j = M.det * v j at hj
  have he : M.cramer rhs j = (A.cramer b j : ℚ) := by
    rw [Matrix.cramer_apply, Matrix.cramer_apply]
    change (M.updateCol j rhs).det = f ((A.updateCol j b).det)
    rw [RingHom.map_det]
    change (M.updateCol j rhs).det = ((A.updateCol j b).map f).det
    rw [Matrix.map_updateCol]
    rfl
  rw [he, hdet] at hj
  change (A.cramer b j : ℚ) / (A.det : ℚ) = v j
  exact (div_eq_iff hpos.ne').mpr (hj.trans (mul_comm _ _))


private theorem rationalNeffFactor_coeff_below {degree k : ℕ} (h : k < degree)
    (moments : ℕ → GaussianRational) :
    (rationalNeffFactor degree moments).coeff k =
      (-1 : ℚ) ^ (degree - k) * (newtonElementary moments (degree - k)).re := by
  unfold rationalNeffFactor
  rw [newtonCoefficientMatrix_cramer, coeff_add, coeff_X_pow, ite_eq_right (ne_of_lt h), zero_add,
    finsetSum_coeff]
  rw [Finset.sum_eq_single k]
  · rw [coeff_monomial]
    let f := algebraMap ℚ GaussianRational
    have hh : (-1 : GaussianRational) ^ (degree - k) = f ((-1 : ℚ) ^ (degree - k)) := by simp [f]
    rw [hh, QuadraticAlgebra.re_mul]
    simp only [f, QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im, mul_zero,
      zero_mul, add_zero, ite_true]
  · intro j _ hne
    exact coeff_monomial_of_ne _ hne.symm
  · exact fun hn => (hn (Finset.mem_range.mpr h)).elim

/-- The dyadic factor coefficient is one signed Cramer numerator divided by the positive
determinant. -/
theorem roundRationalNeffFactor_cramer {degree k : ℕ} (h : k < degree)
    (a : Fin (degree + 1) → GaussianFraction) (precision : ℕ) :
    let T := newtonIntegerMatrix a
    let i : Fin (degree + 1) := ⟨degree - k, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
    let num := (-1 : ℤ) ^ (degree - k) * T.cramer (newtonIntegerRightSide a) (finProdFinEquiv (i,
      (0 : Fin 2)))
    let p := rationalNeffFactor degree (gaussianMomentStream a)
    (roundPolynomialDyadic p precision).coeff k =
      ((2 ^ precision * num / T.det : ℤ) : ℚ) / (2 : ℚ) ^ precision := by
  intro T i num p
  have hp : 0 < T.det := newtonIntegerMatrix_det_pos a
  have hNat : (T.det.toNat : ℤ) = T.det := Int.toNat_of_nonneg hp.le
  have hr := newtonIntegerCramer_ratio a (finProdFinEquiv (i, (0 : Fin 2)))
  have h0 : ((0 : Fin 2) : ℕ) = 0 := rfl
  rw [gaussianInterleavedVector_at, ite_eq_left h0] at hr
  rw [roundPolynomialDyadic_coeff, rationalNeffFactor_coeff_below h, ← hr]
  have hsign : (-1 : ℚ) ^ (degree - k) *
      ((T.cramer (newtonIntegerRightSide a) (finProdFinEquiv (i, (0 : Fin 2))) : ℚ) / (T.det : ℚ)) =
      (num : ℚ) / (T.det : ℚ) := by
    dsimp only [num]
    rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, ← mul_div_assoc]
  rw [hsign]
  unfold rationalDyadicFloor
  rw [mul_comm, ← hNat, Int.cast_natCast, GaussianFraction.floor_scaled, hNat]

end PolynomialSystems
