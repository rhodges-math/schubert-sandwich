import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Symbolic.Row

/-! # Fraction-free polynomial division under real specialization -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial

namespace SymbolicSturmRow

variable {R K : Type*} [CommRing R] [Field K]

private theorem normalizeDivisor_scale (q : K[X]) (b : K) (hb : b ≠ 0) :
    (C b * q) * C (C b * q).leadingCoeff⁻¹ = q * C q.leadingCoeff⁻¹ := by
  rw [leadingCoeff_mul, leadingCoeff_C, mul_inv_rev, C_mul]
  calc
    (C b * q) * (C q.leadingCoeff⁻¹ * C b⁻¹) =
        q * C q.leadingCoeff⁻¹ * (C b * C b⁻¹) := by ring
    _ = q * C q.leadingCoeff⁻¹ := by rw [← C_mul, mul_inv_cancel₀ hb, C_1, mul_one]

private theorem scale_mod (p q : K[X]) (a b : K) (hb : b ≠ 0) :
    (C a * p) % (C b * q) = C a * (p % q) := by
  rw [Polynomial.mod_def (p := C a * p) (q := C b * q), normalizeDivisor_scale q b hb,
    Polynomial.mod_def (p := p) (q := q)]
  simp only [← smul_eq_C_mul, smul_modByMonic]

/-- Normalizing both inputs preserves the degree of each signed remainder. -/
theorem degree_negMod_normalized [DecidableEq K] {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    ((-(normalize p)) % normalize q).natDegree = ((-p) % q).natDegree := by
  have hpn : normalize p = C p.leadingCoeff⁻¹ * p := by
    rw [normalize_apply, coe_normUnit_of_ne_zero hp]
    exact mul_comm _ _
  have hqn : normalize q = C q.leadingCoeff⁻¹ * q := by
    rw [normalize_apply, coe_normUnit_of_ne_zero hq]
    exact mul_comm _ _
  have hpNZ := inv_ne_zero (leadingCoeff_ne_zero.mpr hp)
  have hqNZ := inv_ne_zero (leadingCoeff_ne_zero.mpr hq)
  rw [hpn, hqn, ← mul_neg, scale_mod _ _ _ _ hqNZ, natDegree_C_mul hpNZ]

private theorem scale_div_left (p q : K[X]) (a : K) :
    (C a * p) / q = C a * (p / q) := by
  rw [Polynomial.div_def (p := C a * p) (q := q), Polynomial.div_def (p := p) (q := q)]
  simp only [← smul_eq_C_mul, smul_divByMonic, smul_smul]
  rw [mul_comm]

private theorem scale_div (p q : K[X]) (a b : K) :
    (C a * p) / (C b * q) = C (a / b) * (p / q) := by
  rw [div_C_mul, scale_div_left, ← mul_assoc, ← C_mul, div_eq_mul_inv a b, mul_comm b⁻¹ a]

/-- The quotient keeps the divisor denominator in its numerator. -/
noncomputable def quotient (a b : SymbolicSturmRow R) (m n : ℕ) : SymbolicSturmRow R :=
  ⟨C b.denominator * symbolicSturmQuotient a.numerator b.numerator m n,
    a.denominator * symbolicSturmDivisor b.numerator m n⟩

/-- The remainder needs no contribution from the divisor denominator, since
it depends only on the divisor up to multiplication by a scalar. -/
noncomputable def remainder (a b : SymbolicSturmRow R) (m n : ℕ) : SymbolicSturmRow R :=
  if m < n then a else
    ⟨symbolicSturmRemainder a.numerator b.numerator m n,
      a.denominator * symbolicSturmDivisor b.numerator m n⟩

private theorem divisionData (f : R →+* K) (a b : SymbolicSturmRow R)
    (ha : f a.denominator ≠ 0) (hb : f b.denominator ≠ 0)
    (ha0 : a.specialize f ≠ 0) (hb0 : b.specialize f ≠ 0) :
    let m := (a.specialize f).natDegree
    let n := (b.specialize f).natDegree
    (a.numerator.map f).natDegree = m ∧ (b.numerator.map f).natDegree = n ∧
    a.numerator.map f ≠ 0 ∧ b.numerator.map f ≠ 0 ∧
    f (symbolicSturmDivisor b.numerator m n) ≠ 0 := by
  intro m n
  have hm := numerator_degree f a ha
  have hn := numerator_degree f b hb
  have haN := mt (numerator_zero_iff f a ha).mp ha0
  have hbN := mt (numerator_zero_iff f b hb).mp hb0
  refine ⟨hm, hn, haN, hbN, ?_⟩
  have hn' : (b.numerator.map f).natDegree = n := hn
  rw [map_symbolicSturmDivisor, symbolicSturmDivisor, ← hn', coeff_natDegree]
  exact pow_ne_zero _ (leadingCoeff_ne_zero.mpr hbN)

/-- The quotient row computes Euclidean division with a valid shared denominator. -/
theorem specialize_quotient (f : R →+* K) (a b : SymbolicSturmRow R)
    (ha : f a.denominator ≠ 0) (hb : f b.denominator ≠ 0)
    (ha0 : a.specialize f ≠ 0) (hb0 : b.specialize f ≠ 0)
    (hdeg : (b.specialize f).natDegree ≤ (a.specialize f).natDegree) :
    let r := a.quotient b (a.specialize f).natDegree (b.specialize f).natDegree
    f r.denominator ≠ 0 ∧ r.specialize f = a.specialize f / b.specialize f := by
  intro r
  obtain ⟨hm, hn, haN, hbN, hd⟩ := divisionData f a b ha hb ha0 hb0
  let m := (a.specialize f).natDegree
  let n := (b.specialize f).natDegree
  let D := symbolicSturmDivisor (b.numerator.map f) m n
  have hNZ : f r.denominator ≠ 0 := by
    change f (a.denominator * symbolicSturmDivisor b.numerator m n) ≠ 0
    rw [map_mul]
    exact mul_ne_zero ha hd
  refine ⟨hNZ, specialize_eq f r _ hNZ ?_⟩
  change (C b.denominator * symbolicSturmQuotient a.numerator b.numerator m n).map f =
    C (f (a.denominator * symbolicSturmDivisor b.numerator m n)) * _
  rw [Polynomial.map_mul, map_C, map_symbolicSturmQuotient, map_mul, map_symbolicSturmDivisor]
  have hQ := symbolicSturmQuotient_eq haN hbN (by omega)
  rw [hm, hn] at hQ
  change C (f b.denominator) * symbolicSturmQuotient (a.numerator.map f) (b.numerator.map f) m n =
    C (f a.denominator * D) * (a.specialize f / b.specialize f)
  rw [hQ]
  change C (f b.denominator) * (C D * (a.numerator.map f / b.numerator.map f)) =
    C (f a.denominator * D) * (a.specialize f / b.specialize f)
  rw [numerator_map f a ha, numerator_map f b hb, scale_div]
  have hx : f b.denominator * D * (f a.denominator / f b.denominator) = f a.denominator * D := by
    calc
      _ = D * ((f a.denominator / f b.denominator) * f b.denominator) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hb, mul_comm]
  calc
    _ =
      C (f b.denominator * D * (f a.denominator / f b.denominator)) *
        (a.specialize f / b.specialize f) := by rw [C_mul, C_mul, mul_assoc, mul_assoc]
    _ = _ := by rw [hx]

/-- The remainder computes Euclidean reduction at all exact nonzero input degrees. -/
theorem specialize_remainder (f : R →+* K) (a b : SymbolicSturmRow R)
    (ha : f a.denominator ≠ 0) (hb : f b.denominator ≠ 0)
    (ha0 : a.specialize f ≠ 0) (hb0 : b.specialize f ≠ 0) :
    let r := a.remainder b (a.specialize f).natDegree (b.specialize f).natDegree
    f r.denominator ≠ 0 ∧ r.specialize f = a.specialize f % b.specialize f := by
  intro r
  obtain ⟨hm, hn, haN, hbN, hd⟩ := divisionData f a b ha hb ha0 hb0
  let m := (a.specialize f).natDegree
  let n := (b.specialize f).natDegree
  let D := symbolicSturmDivisor (b.numerator.map f) m n
  by_cases h : m < n
  · have hlt : (a.specialize f).degree < (b.specialize f).degree := by
      rw [degree_eq_natDegree ha0, degree_eq_natDegree hb0]
      exact WithBot.coe_lt_coe.mpr h
    have hr : r = a := ite_eq_left h
    rw [hr]
    exact ⟨ha, ((mod_eq_self_iff hb0).mpr hlt).symm⟩
  have hr : r = ⟨symbolicSturmRemainder a.numerator b.numerator m n,
      a.denominator * symbolicSturmDivisor b.numerator m n⟩ := ite_eq_right h
  have hNZ : f r.denominator ≠ 0 := by
    rw [hr]
    change f (a.denominator * symbolicSturmDivisor b.numerator m n) ≠ 0
    rw [map_mul]
    exact mul_ne_zero ha hd
  refine ⟨hNZ, specialize_eq f r _ hNZ ?_⟩
  rw [hr]
  change (symbolicSturmRemainder a.numerator b.numerator m n).map f =
    C (f (a.denominator * symbolicSturmDivisor b.numerator m n)) * _
  rw [map_symbolicSturmRemainder, map_mul, map_symbolicSturmDivisor]
  have hrem := symbolicSturmRemainder_eq haN hbN (by omega)
  rw [hm, hn] at hrem
  change symbolicSturmRemainder (a.numerator.map f) (b.numerator.map f) m n =
    C (f a.denominator * D) * (a.specialize f % b.specialize f)
  rw [hrem]
  change C D * (a.numerator.map f % b.numerator.map f) =
    C (f a.denominator * D) * (a.specialize f % b.specialize f)
  rw [numerator_map f a ha, numerator_map f b hb, scale_mod _ _ _ _ hb,
    ← mul_assoc, ← C_mul, mul_comm D (f a.denominator)]

end SymbolicSturmRow

end PolynomialSystems
