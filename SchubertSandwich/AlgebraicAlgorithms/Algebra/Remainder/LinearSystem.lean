import SchubertSandwich.AlgebraicAlgorithms.Algebra.Remainder.Span
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

/-! # Isolating each monic remainder by coefficient equations -/

namespace PolynomialSystems

open Polynomial

variable {K : Type*} [Field K]

/-- A monic output of degree j from bounded multiples of the original pair.
Its equations require coefficient j to be one and all higher coefficients to vanish. -/
def RemainderMonicSolution (P Q : Polynomial K) (j : ℕ) (v : Polynomial K × Polynomial K) : Prop :=
  v.1.degree < (Q.natDegree - j : ℕ) ∧ v.2.degree < (P.natDegree - j : ℕ) ∧
    IsMonicOfDegree (v.1 * P + v.2 * Q) j

private theorem remainder_coefficients_zero {P Q a b c d s t : Polynomial K} {j : ℕ}
    (hdet : a * d - b * c = 1) (hold : a * P + b * Q ≠ 0) (hcur : c * P + d * Q ≠ 0)
    (hd : d ≠ 0) (hdeg : (a * P + b * Q).natDegree + d.natDegree = P.natDegree)
    (hbd : b.degree < d.degree) (hj : (c * P + d * Q).natDegree = j)
    (hjo : j < (a * P + b * Q).natDegree)
    (hlt : (s * P + t * Q).degree < j) (ht : t.degree < (P.natDegree - j : ℕ)) :
    s = 0 ∧ t = 0 := by
  let u := s * d - t * c
  let v := t * a - s * b
  have ⟨hs, ht'⟩ := remainder_matrix_inverse (s := s) (t := t) hdet
  change u * a + v * c = s at hs
  change u * b + v * d = t at ht'
  have hf : u * (a * P + b * Q) + v * (c * P + d * Q) = s * P + t * Q := by
    calc
      _ = (u * a + v * c) * P + (u * b + v * d) * Q := by ring
      _ = _ := by rw [hs, ht']
  have hu : u = 0 := remainder_left_multiplier_eq_zero hold hcur hd hdeg hbd hj.le hjo
    (by rw [hf]; exact natDegree_le_of_degree_le hlt.le) (by rwa [ht'])
  have hv : v = 0 := by
    by_contra h
    have hin : (v * (c * P + d * Q)).degree < j := by
      rw [hu, zero_mul, zero_add] at hf
      rwa [hf]
    have hltNat := (natDegree_lt_iff_degree_lt (mul_ne_zero h hcur)).mpr hin
    rw [natDegree_mul h hcur, hj] at hltNat
    omega
  simpa [hu, hv] using And.intro hs.symm ht'.symm

/-- At a remainder degree, at most one monic solution has the prescribed
coefficient bounds. Apply the degree argument to the difference of two solutions. -/
theorem remainderMonicSolution_unique {P Q a b c d : Polynomial K} {j : ℕ}
    (hdet : a * d - b * c = 1) (hold : a * P + b * Q ≠ 0) (hcur : c * P + d * Q ≠ 0)
    (hd : d ≠ 0) (hdeg : (a * P + b * Q).natDegree + d.natDegree = P.natDegree)
    (hbd : b.degree < d.degree) (hj : (c * P + d * Q).natDegree = j)
    (hjo : j < (a * P + b * Q).natDegree)
    {x y : Polynomial K × Polynomial K}
    (hx : RemainderMonicSolution P Q j x) (hy : RemainderMonicSolution P Q j y) : x = y := by
  have hdif : (x.1 - y.1) * P + (x.2 - y.2) * Q =
      (x.1 * P + x.2 * Q) - (y.1 * P + y.2 * Q) := by ring
  have hlt : ((x.1 - y.1) * P + (x.2 - y.2) * Q).degree < j := by
    rw [hdif, degree_lt_iff_coeff_zero]
    intro k hk
    rw [coeff_sub, hx.2.2.coeff_eq hy.2.2 hk, sub_self]
  have ht : (x.2 - y.2).degree < (P.natDegree - j : ℕ) :=
    (degree_sub_le _ _).trans_lt (max_lt hx.2.1 hy.2.1)
  obtain ⟨he, hf⟩ := remainder_coefficients_zero hdet hold hcur hd hdeg hbd hj hjo hlt ht
  exact Prod.ext (sub_eq_zero.mp he) (sub_eq_zero.mp hf)

/-- Normalize a signed remainder to obtain a solution at its degree. -/
theorem remainderMonicSolution_exists {P Q c d : Polynomial K} {j : ℕ}
    (hcur : c * P + d * Q ≠ 0) (hj : (c * P + d * Q).natDegree = j)
    (hc : c.degree < (Q.natDegree - j : ℕ)) (hd : d.degree < (P.natDegree - j : ℕ)) :
    ∃ v, RemainderMonicSolution P Q j v ∧
      v.1 * P + v.2 * Q = (c * P + d * Q) * C ((c * P + d * Q).leadingCoeff)⁻¹ := by
  let r := c * P + d * Q
  let k := (r.leadingCoeff)⁻¹
  have hk : k ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hcur)
  have he : (C k * c) * P + (C k * d) * Q = r * C k := by dsimp [r]; ring
  refine ⟨(C k * c, C k * d), ?_, he⟩
  change (C k * c).degree < (Q.natDegree - j : ℕ) ∧
    (C k * d).degree < (P.natDegree - j : ℕ) ∧
    IsMonicOfDegree ((C k * c) * P + (C k * d) * Q) j
  refine ⟨by simpa only [degree_C_mul hk] using hc, by simpa only [degree_C_mul hk] using hd, ?_⟩
  rw [he]
  exact ⟨(natDegree_mul_C hk).trans hj, monic_mul_leadingCoeff_inv hcur⟩

/-- If a bounded nonzero row has lower degree, adding it to any solution preserves
all the monic coefficient equations. So this system has no unique solution. -/
theorem remainderMonicSolution_not_unique {P Q c d : Polynomial K} {j : ℕ}
    (hd0 : d ≠ 0) (hdeg : (c * P + d * Q).natDegree < j)
    (hc : c.degree < (Q.natDegree - j : ℕ)) (hd : d.degree < (P.natDegree - j : ℕ)) :
    ¬ ∃! v, RemainderMonicSolution P Q j v := by
  rintro ⟨v, hv, huniq⟩
  let w := (v.1 + c, v.2 + d)
  have hfirst : (v.1 + c).degree < (Q.natDegree - j : ℕ) :=
    (degree_add_le _ _).trans_lt (max_lt hv.1 hc)
  have hsecond : (v.2 + d).degree < (P.natDegree - j : ℕ) :=
    (degree_add_le _ _).trans_lt (max_lt hv.2.1 hd)
  have hsum : (v.1 + c) * P + (v.2 + d) * Q = (v.1 * P + v.2 * Q) + (c * P + d * Q) := by
    ring
  have hmonic : IsMonicOfDegree ((v.1 + c) * P + (v.2 + d) * Q) j := by
    rw [hsum]
    exact hv.2.2.add_right hdeg
  have he := congrArg Prod.snd (huniq w ⟨hfirst, hsecond, hmonic⟩)
  change v.2 + d = v.2 at he
  exact hd0 (add_left_cancel (he.trans (add_zero v.2).symm))

end PolynomialSystems
