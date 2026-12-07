import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Symbolic.Row
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Symbolic.Scale
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.DegreeMask

/-! # Polynomial pivot tests and normalized rows of the specialized Sturm chain -/

namespace PolynomialSystems

open Polynomial Matrix
open scoped Polynomial Matrix BigOperators

namespace SymbolicSturmRow

variable {R K : Type*} [CommRing R] [Field K]

/-- The selected top-degree coefficient is the denominator of the monic normalization. -/
noncomputable def normalized (r : SymbolicSturmRow R) (m : ℕ) : SymbolicSturmRow R :=
  ⟨r.numerator, r.numerator.coeff m⟩

/-- The normalized row specializes exactly to the monic field normalization. -/
theorem specialize_normalized [DecidableEq K] (f : R →+* K) (r : SymbolicSturmRow R)
    (h : f r.denominator ≠ 0) (hp : r.specialize f ≠ 0) :
    let a := r.normalized (r.specialize f).natDegree
    f a.denominator ≠ 0 ∧ a.specialize f = normalize (r.specialize f) := by
  intro a
  let p := r.specialize f
  have hl : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have hd : f a.denominator = f r.denominator * p.leadingCoeff := by
    change f (r.numerator.coeff p.natDegree) = _
    rw [← coeff_map, numerator_map f r h, coeff_C_mul, coeff_natDegree]
  have hn : f a.denominator ≠ 0 := by
    rw [hd]
    exact mul_ne_zero h hl
  refine ⟨hn, specialize_eq f a _ hn ?_⟩
  change r.numerator.map f = C (f a.denominator) * normalize p
  rw [numerator_map f r h, hd, normalize_apply, coe_normUnit_of_ne_zero hp]
  change C (f r.denominator) * p =
    C (f r.denominator * p.leadingCoeff) * (p * C p.leadingCoeff⁻¹)
  rw [mul_comm p, ← mul_assoc, ← C_mul, mul_assoc, mul_inv_cancel₀ hl, mul_one]

/-- A row is obtained by the Cramer numerator and the determinant denominator. -/
noncomputable def cramerRow (a b : SymbolicSturmRow R) (m n j : ℕ) : SymbolicSturmRow R :=
  ⟨symbolicSturmNumerator a.numerator b.numerator m n j,
    (symbolicSturmMatrix a.numerator b.numerator m n j).det⟩

/-- The fraction-free determinant test does not depend on the two scalar denominators. -/
theorem cramerRow_det_iff (f : R →+* K) (a b : SymbolicSturmRow R) (j : ℕ)
    (ha : f a.denominator ≠ 0) (hb : f b.denominator ≠ 0) :
    let p := a.specialize f
    let q := b.specialize f
    f (a.cramerRow b p.natDegree q.natDegree j).denominator ≠ 0 ↔
      (remainderSylvesterMatrix p q j).det ≠ 0 := by
  intro p q
  change f (symbolicSturmMatrix a.numerator b.numerator p.natDegree q.natDegree j).det ≠ 0 ↔ _
  rw [RingHom.map_det]
  change ((symbolicSturmMatrix a.numerator b.numerator _ _ _).map f).det ≠ 0 ↔ _
  rw [map_symbolicSturmMatrix, numerator_map f a ha, numerator_map f b hb,
    symbolicSturmDet_scaled_ne_zero_iff p q p.natDegree q.natDegree j ha hb,
    symbolicSturmMatrix_eq]

/-- Specialization yields the exact monic Cramer row if the degree pivot is present. -/
theorem specialize_cramerRow [Infinite K] (f : R →+* K) (a b : SymbolicSturmRow R) (j : ℕ)
    (ha : f a.denominator ≠ 0) (hb : f b.denominator ≠ 0)
    (hpivot : (remainderSylvesterMatrix (a.specialize f) (b.specialize f) j).det ≠ 0) :
    let p := a.specialize f
    let q := b.specialize f
    let r := a.cramerRow b p.natDegree q.natDegree j
    f r.denominator ≠ 0 ∧ r.specialize f = remainderMonicPolynomial p q j := by
  intro p q r
  have hn : f r.denominator ≠ 0 := (cramerRow_det_iff f a b j ha hb).mpr hpivot
  refine ⟨hn, specialize_eq f r _ hn ?_⟩
  let d := fun i => symbolicSturmColumnScale p.natDegree q.natDegree j
    (f a.denominator) (f b.denominator) i
  have hden : f r.denominator = (remainderSylvesterMatrix p q j).det * ∏ i, d i := by
    change f (symbolicSturmMatrix a.numerator b.numerator p.natDegree q.natDegree j).det = _
    rw [RingHom.map_det]
    change ((symbolicSturmMatrix a.numerator b.numerator _ _ _).map f).det = _
    rw [map_symbolicSturmMatrix, numerator_map f a ha, numerator_map f b hb,
      symbolicSturmDet_scaled, symbolicSturmMatrix_eq]
  change (symbolicSturmNumerator a.numerator b.numerator p.natDegree q.natDegree j).map f = _
  rw [map_symbolicSturmNumerator, numerator_map f a ha, numerator_map f b hb,
    symbolicSturmNumerator_scaled, symbolicSturmNumerator_eq p q j hpivot, hden, C_mul,
    mul_assoc, mul_left_comm]

/-- Degree flags are evaluated as polynomial nonvanishing, including the forced top degree. -/
noncomputable def pivotTest (a b : SymbolicSturmRow R) (m n j : ℕ) : R :=
  if j = m then 1 else if j ≤ n then (a.cramerRow b m n j).denominator else 0

/-- The symbolic pivot test is nonzero exactly when the corresponding specialized Sturm degree mask
is true. -/
theorem pivotTest_spec [DecidableEq K] (f : R →+* K) (a b : SymbolicSturmRow R) (j : ℕ)
    (ha : f a.denominator ≠ 0) (hb : f b.denominator ≠ 0) :
    let p := a.specialize f
    let q := b.specialize f
    f (a.pivotTest b p.natDegree q.natDegree j) ≠ 0 ↔ sturmDegreeMask p q j = true := by
  intro p q
  by_cases hp : j = p.natDegree
  · simp [pivotTest, sturmDegreeMask, hp]
  by_cases hq : j ≤ q.natDegree
  · simp only [pivotTest, sturmDegreeMask, hp, hq, ite_false, ite_true, decide_eq_true_eq]
    exact cramerRow_det_iff f a b j ha hb
  · simp [pivotTest, sturmDegreeMask, hp, hq]

/-- The normalized initial row has the degree tag of the first input. Every other
normalized row uses the selected Cramer fraction. -/
noncomputable def normalizedAt (a b : SymbolicSturmRow R) (m n j : ℕ) : SymbolicSturmRow R :=
  if j = m then a.normalized m else a.cramerRow b m n j

/-- The polynomial fraction for an active degree is the normalized row used by
the determinant Sturm chain. -/
theorem specialize_normalizedAt [DecidableEq K] [Infinite K] (f : R →+* K)
    (a b : SymbolicSturmRow R) (j : ℕ)
    (ha : f a.denominator ≠ 0) (hb : f b.denominator ≠ 0) (hp : a.specialize f ≠ 0)
    (hflag : f (a.pivotTest b (a.specialize f).natDegree (b.specialize f).natDegree j) ≠ 0) :
    let p := a.specialize f
    let q := b.specialize f
    let r := a.normalizedAt b p.natDegree q.natDegree j
    f r.denominator ≠ 0 ∧ r.specialize f =
      if j = p.natDegree then normalize p else remainderMonicPolynomial p q j := by
  intro p q r
  change f (a.pivotTest b p.natDegree q.natDegree j) ≠ 0 at hflag
  by_cases h : j = p.natDegree
  · simpa only [r, normalizedAt, h, ite_true] using specialize_normalized f a ha hp
  have hle : j ≤ q.natDegree := by
    by_contra! hgt
    apply hflag
    simp only [pivotTest, h, not_le.mpr hgt, ite_false, map_zero]
  have hdet : f (a.cramerRow b p.natDegree q.natDegree j).denominator ≠ 0 := by
    simpa only [pivotTest, h, hle, ite_false, ite_true] using hflag
  simpa only [r, normalizedAt, h, ite_false] using
    specialize_cramerRow f a b j ha hb ((cramerRow_det_iff f a b j ha hb).mp hdet)

end SymbolicSturmRow

end PolynomialSystems
