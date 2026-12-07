import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.GeneralSturmMask

/-! # The least nonsingular coefficient frame and the normalized common factor -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial

variable {K : Type*} [Field K] [DecidableEq K]

private theorem degree_mul_bound {u p : K[X]} {n : ℕ}
    (h : u.degree < n) : (u * p).degree < (n + p.natDegree : ℕ) := by
  by_cases hu : u = 0
  · simp [hu]
  by_cases hp : p = 0
  · simp [hp]
  have hprod : u * p ≠ 0 := mul_ne_zero hu hp
  rw [degree_eq_natDegree hu] at h
  rw [degree_eq_natDegree hprod, natDegree_mul hu hp]
  exact_mod_cast Nat.add_lt_add_right (WithBot.coe_lt_coe.mp h) p.natDegree

private theorem coprime_monicSolution_zero {p q : K[X]} (hp : 0 < p.natDegree) (hq : q ≠ 0)
    (hc : IsCoprime p q) : ∃! v, RemainderMonicSolution p q 0 v := by
  obtain ⟨a, b, h⟩ := hc
  let u := a % q
  let v := b + (a / q) * p
  have hu : u.degree < q.natDegree := by
    rw [← degree_eq_natDegree hq]
    exact degree_mod_lt a hq
  have he : u * p + v * q = 1 := by
    dsimp only [u, v]
    rw [EuclideanDomain.mod_eq_sub_mul_div]
    calc
      _ = a * p + b * q := by ring
      _ = 1 := h
  have hv : v.degree < p.natDegree := by
    by_cases hv₀ : v = 0
    · simp [hv₀]
    have htarget : (v * q).degree < (p.natDegree + q.natDegree : ℕ) := by
      have hvq : v * q = 1 - u * p := by rw [← he]; ring
      rw [hvq]
      refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [degree_one]
        exact_mod_cast hp.trans_le (Nat.le_add_right _ _)
      · simpa only [Nat.add_comm] using degree_mul_bound (p := p) hu
    rw [degree_eq_natDegree (mul_ne_zero hv₀ hq), natDegree_mul hv₀ hq] at htarget
    rw [degree_eq_natDegree hv₀]
    exact_mod_cast Nat.lt_of_add_lt_add_right (WithBot.coe_lt_coe.mp htarget)
  refine ⟨(u, v), ⟨by simpa only [Nat.sub_zero] using hu,
    by simpa only [Nat.sub_zero] using hv, by rw [he]; exact ⟨natDegree_one, monic_one⟩⟩, ?_⟩
  intro w hw
  have hsign (r : K[X]) (hr : IsMonicOfDegree r 0) : r = 1 := by
    have hc := hr.monic
    change r.leadingCoeff = 1 at hc
    rw [← coeff_natDegree, hr.natDegree_eq] at hc
    rw [eq_C_of_natDegree_eq_zero hr.natDegree_eq, hc, C_1]
  have hsum : w.1 * p + w.2 * q = 1 := hsign _ hw.2.2
  have hd : (w.1 - u) * p + (w.2 - v) * q = 0 := by
    calc
      _ = (w.1 * p + w.2 * q) - (u * p + v * q) := by ring
      _ = 0 := by rw [hsum, he, sub_self]
  have hdiv : q ∣ (w.1 - u) * p := by
    rw [eq_neg_of_add_eq_zero_left hd, ← neg_mul]
    exact dvd_mul_left _ _
  have hdiv : q ∣ w.1 - u := (show IsCoprime p q from ⟨a, b, h⟩).symm.dvd_of_dvd_mul_right hdiv
  have hbound : (w.1 - u).degree < q.natDegree :=
    (degree_sub_le _ _).trans_lt (max_lt (by simpa only [Nat.sub_zero] using hw.1) hu)
  have hfirst : w.1 = u := by
    by_cases h0 : w.1 - u = 0
    · exact sub_eq_zero.mp h0
    · have hbound' : (w.1 - u).degree < q.degree := by rwa [degree_eq_natDegree hq]
      exact (not_le_of_gt hbound' (degree_le_of_dvd hdiv h0)).elim
  rw [hfirst, sub_self, zero_mul, zero_add] at hd
  exact Prod.ext hfirst (sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right hq))

/-- Candidate degrees below the gcd have no monic row. -/
theorem remainderSylvesterMatrix_zero_below_gcd {p q : K[X]} {j : ℕ}
    (hj : j < (EuclideanDomain.gcd p q).natDegree)
    (hp : j < p.natDegree) (hq : j ≤ q.natDegree) :
    (remainderSylvesterMatrix p q j).det = 0 := by
  by_contra! hne
  have hrow := remainderMonicPolynomial_isMonicOfDegree hp hq hne
  have hdiv := dvd_remainderMonicPolynomial (EuclideanDomain.gcd_dvd_left p q)
    (EuclideanDomain.gcd_dvd_right p q) j
  have hle := natDegree_le_of_dvd hdiv hrow.monic.ne_zero
  rw [hrow.natDegree_eq] at hle
  exact (not_le_of_gt hj) hle

/-- When the first polynomial has larger degree than the gcd, the frame at the
gcd degree is nonsingular even if the two input degrees coincide. -/
theorem remainderSylvesterMatrix_at_gcd {P Q : K[X]} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hLt : (EuclideanDomain.gcd P Q).natDegree < P.natDegree) :
    let j := (EuclideanDomain.gcd P Q).natDegree
    (remainderSylvesterMatrix P Q j).det ≠ 0 ∧
      remainderMonicPolynomial P Q j = normalize (EuclideanDomain.gcd P Q) := by
  intro j
  let g := normalize (EuclideanDomain.gcd P Q)
  have hgdeg : g.natDegree = j := natDegree_normalize
  have hjQ : j ≤ Q.natDegree := natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right P Q) hQ
  obtain ⟨p, q, hm, heP, heQ, hp, hq, hcop⟩ := normalizedCommonFactor hP hQ
  change g.Monic at hm
  change g * p = P at heP
  change g * q = Q at heQ
  have hpdeg : 0 < p.natDegree := by
    change j < P.natDegree at hLt
    rw [← heP, natDegree_mul hm.ne_zero hp, hgdeg] at hLt
    omega
  have hdet : (remainderSylvesterMatrix P Q j).det ≠ 0 := by
    rw [remainderSylvesterMatrix_det_ne_zero_iff hLt hjQ]
    have hreduce (v : K[X] × K[X]) :
        RemainderMonicSolution P Q j v ↔ RemainderMonicSolution p q 0 v := by
      simpa only [heP, heQ, hgdeg, Nat.sub_self] using remainderMonicSolution_mul_monic_iff hm
        hp hq hgdeg.le v
    obtain ⟨v, hv, huniq⟩ := coprime_monicSolution_zero hpdeg hq hcop
    exact ⟨v, (hreduce v).mpr hv, fun x hx => huniq x ((hreduce x).mp hx)⟩
  refine ⟨hdet, ?_⟩
  have hr := remainderMonicPolynomial_isMonicOfDegree hLt hjQ hdet
  have hpdiv : g ∣ P := ⟨p, heP.symm⟩
  have hqdiv : g ∣ Q := ⟨q, heQ.symm⟩
  have hrdiv := dvd_remainderMonicPolynomial hpdiv hqdiv j
  exact (eq_of_dvd_of_natDegree_le_of_leadingCoeff hrdiv (by rw [hr.natDegree_eq, hgdeg])
    (show g.leadingCoeff = _ from hm.trans hr.monic.symm)).symm

end PolynomialSystems
