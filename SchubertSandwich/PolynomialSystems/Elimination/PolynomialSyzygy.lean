import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.DegreeLT

/-! # Bounded polynomial syzygies and the gcd -/

namespace PolynomialSystems

open Polynomial

variable {K : Type*} [Field K] [DecidableEq K]

private theorem gcd_ne_zero_of_left {p q : Polynomial K} (hp : p ≠ 0) :
    EuclideanDomain.gcd p q ≠ 0 := by
  intro h
  exact hp (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_left _ _))

/-- The quotients of two polynomials by their gcd satisfy a Bézout identity. -/
theorem isCoprime_euclideanGcd_quotients {p q : Polynomial K} (hp : p ≠ 0) :
    IsCoprime (p / EuclideanDomain.gcd p q) (q / EuclideanDomain.gcd p q) := by
  let g := EuclideanDomain.gcd p q
  have hg := gcd_ne_zero_of_left (q := q) hp
  have hP : g * (p / g) = p := EuclideanDomain.mul_div_cancel' hg (EuclideanDomain.gcd_dvd_left _ _)
  have hQ : g * (q / g) = q := EuclideanDomain.mul_div_cancel' hg (EuclideanDomain.gcd_dvd_right _
    _)
  refine ⟨EuclideanDomain.gcdA p q, EuclideanDomain.gcdB p q, mul_left_cancel₀ hg ?_⟩
  calc
    g * (EuclideanDomain.gcdA p q * (p / g) + EuclideanDomain.gcdB p q * (q / g)) =
        p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q := by
      rw [mul_add]
      conv_lhs => rw [mul_left_comm g (EuclideanDomain.gcdA p q), hP,
        mul_left_comm g (EuclideanDomain.gcdB p q), hQ]
      rw [mul_comm (EuclideanDomain.gcdA p q), mul_comm (EuclideanDomain.gcdB p q)]
    _ = g := (EuclideanDomain.gcd_eq_gcd_ab p q).symm
    _ = g * 1 := (mul_one g).symm

/-- The degree of each nonzero quotient by the gcd subtracts the gcd degree. -/
theorem natDegree_div_euclideanGcd_right {p q : Polynomial K} (hq : q ≠ 0) :
    (q / EuclideanDomain.gcd p q).natDegree = q.natDegree - (EuclideanDomain.gcd p q).natDegree :=
      by
  let g := EuclideanDomain.gcd p q
  have hg : g ≠ 0 := fun h => hq (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_right _ _))
  have hprod : g * (q / g) = q := EuclideanDomain.mul_div_cancel' hg
    (EuclideanDomain.gcd_dvd_right _ _)
  have hq' : q / g ≠ 0 := (mul_ne_zero_iff.mp (hprod ▸ hq)).2
  have h := congrArg natDegree (hprod : g * (q / g) = q)
  rw [natDegree_mul hg hq'] at h
  change (q / g).natDegree = q.natDegree - g.natDegree
  omega

/-- The two bounded multipliers in the Sylvester kernel are uniquely given by
one multiplier whose degree is below the gcd degree. -/
theorem bounded_syzygy_iff {p q u v : Polynomial K} (hp : p ≠ 0) (hq : q ≠ 0)
    (hu : u.degree < q.natDegree) :
    u * p + v * q = 0 ↔ ∃! r : degreeLT K (EuclideanDomain.gcd p q).natDegree,
      u = (r : Polynomial K) * (q / EuclideanDomain.gcd p q) ∧
      v = -(r : Polynomial K) * (p / EuclideanDomain.gcd p q) := by
  let g := EuclideanDomain.gcd p q
  let P := p / g
  let Q := q / g
  have hg := gcd_ne_zero_of_left (q := q) hp
  have hP : g * P = p := EuclideanDomain.mul_div_cancel' hg (EuclideanDomain.gcd_dvd_left _ _)
  have hQ : g * Q = q := EuclideanDomain.mul_div_cancel' hg (EuclideanDomain.gcd_dvd_right _ _)
  have hQ₀ : Q ≠ 0 := by intro h; rw [h, mul_zero] at hQ; exact hq hQ.symm
  have hShift : u * p + v * q = g * (u * P + v * Q) := by rw [← hP, ← hQ]; ring
  rw [hShift, mul_eq_zero, or_iff_right hg]
  change u * P + v * Q = 0 ↔ ∃! r : degreeLT K g.natDegree,
    u = (r : Polynomial K) * Q ∧ v = -(r : Polynomial K) * P
  constructor
  · intro h
    have hEq : u * P = -(v * Q) := eq_neg_of_add_eq_zero_left h
    have hDiv : Q ∣ u * P := by
      rw [hEq, ← neg_mul]
      exact dvd_mul_left Q (-v)
    obtain ⟨r, hr⟩ := (isCoprime_euclideanGcd_quotients (q := q) hp).symm.dvd_of_dvd_mul_right hDiv
    rw [mul_comm Q r] at hr
    have hV : v = -r * P := by
      apply mul_right_cancel₀ hQ₀
      have heq : v * Q = -(u * P) := eq_neg_of_add_eq_zero_right h
      rw [heq, hr]
      ring
    have hDeg : r ∈ degreeLT K g.natDegree := by
      apply mem_degreeLT.mpr
      by_cases hz : r = 0
      · simp [hz]
      have hu₀ : u ≠ 0 := by rw [hr]; exact mul_ne_zero hz hQ₀
      have hD := (natDegree_lt_iff_degree_lt hu₀).mpr hu
      rw [hr, natDegree_mul hz hQ₀] at hD
      have hQd := natDegree_div_euclideanGcd_right (p := p) hq
      have hBound : g.natDegree ≤ q.natDegree := natDegree_le_of_dvd
        (EuclideanDomain.gcd_dvd_right _ _) hq
      apply (natDegree_lt_iff_degree_lt hz).mp
      change Q.natDegree = q.natDegree - g.natDegree at hQd
      omega
    refine ⟨⟨r, hDeg⟩, ⟨hr, hV⟩, fun r' hr' => ?_⟩
    apply Subtype.ext
    exact mul_right_cancel₀ hQ₀ (hr'.1.symm.trans hr)
  · rintro ⟨r, ⟨hr, hv'⟩, _⟩
    rw [hr, hv']
    ring

end PolynomialSystems
