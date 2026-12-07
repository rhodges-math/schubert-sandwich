import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelCandBits
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Remainder.CramerCapacity
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TaylorWidth

/-! # Candidate bank, row math (part A): the linear quotient of two monic rows, and scaling

`monic_quotient_root`: for monic `f` of degree `j + 1` and monic `g` of degree `j`, the quotient
`f / g = X + (f_j - g_{j-1})`, so its root is `g_{j-1} - f_j`.
`quotientRootAt_C_mul`: scaling both inputs by a nonzero constant changes neither the degree mask
nor the normalized rows.
-/

namespace RelativizedClasses

open Polynomial PolynomialSystems
open scoped Polynomial

/-- The linear quotient of consecutive monic degrees has root equal to the stated coefficient
difference. -/
theorem monic_quotient_root {f g : ℚ[X]} {j : ℕ} (hf : f.IsMonicOfDegree (j + 1))
    (hg : g.IsMonicOfDegree j) :
    determinantLinearQuotientRoot f g = some ((if j = 0 then 0 else g.coeff (j - 1)) -
      f.coeff j) := by
  have hf0 : f ≠ 0 := hf.monic.ne_zero
  have hg0 : g ≠ 0 := hg.monic.ne_zero
  have hdeg : f.natDegree = g.natDegree + 1 := by rw [hf.natDegree_eq, hg.natDegree_eq]
  have hfj1 : f.coeff (j + 1) = 1 := by
    rw [← hf.natDegree_eq]; exact hf.monic.coeff_natDegree
  have hgj : g.coeff j = 1 := by
    rw [← hg.natDegree_eq]; exact hg.monic.coeff_natDegree
  let c : ℚ := f.coeff j - (if j = 0 then 0 else g.coeff (j - 1))
  have hgX (k : ℕ) : (g * (X + C c)).coeff k = (if k = 0 then 0 else g.coeff (k - 1)) + c *
    g.coeff k := by
    rw [mul_add, coeff_add, coeff_mul_C, mul_comm (g.coeff k) c]
    rcases k with _ | k
    · simp
    · simp [coeff_mul_X]
  have hrem : degree (f - g * (X + C c)) < degree g := by
    rw [degree_eq_natDegree hg0, hg.natDegree_eq, degree_lt_iff_coeff_zero]
    intro m hm
    rw [coeff_sub, hgX]
    rcases Nat.lt_or_ge (j + 1) m with hlt | hle
    · have h1 : f.coeff m = 0 := coeff_eq_zero_of_natDegree_lt (by rw [hf.natDegree_eq]; exact hlt)
      have h2 : g.coeff m = 0 := coeff_eq_zero_of_natDegree_lt (by rw [hg.natDegree_eq]; omega)
      have h3 : g.coeff (m - 1) = 0 := coeff_eq_zero_of_natDegree_lt (by
        rw [hg.natDegree_eq]; omega)
      rw [h1, h2, h3]
      simp
    · rcases Nat.eq_or_lt_of_le hm with he | hlt
      · subst he
        rw [hgj]
        simp only [c]
        ring
      · have hm1 : m = j + 1 := by omega
        subst hm1
        have h2 : g.coeff (j + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by
          rw [hg.natDegree_eq]; omega)
        rw [hfj1, h2, Nat.add_sub_cancel, hgj]
        simp
  have hq : f /ₘ g = X + C c :=
    (div_modByMonic_unique (X + C c) (f - g * (X + C c)) hg.monic ⟨by ring, hrem⟩).1
  rw [determinantLinearQuotientRoot_eq hf0 hg0 hdeg, ← divByMonic_eq_div f hg.monic, hq]
  simp only [coeff_add, coeff_X_zero, coeff_X_one, coeff_C, one_ne_zero, ↓reduceIte,
    zero_add, add_zero, div_one, c]
  congr 1
  ring

private theorem normalize_C_mul {l : ℚ} (hl : l ≠ 0) (p : ℚ[X]) : normalize (C l * p)
    = normalize p := by
  rw [normalize_mul,
    normalize_eq_one.mpr (isUnit_C.mpr hl.isUnit), one_mul]

private theorem mask_C_mul {U V : ℚ[X]} {l : ℚ} (hl : l ≠ 0) (hU : U ≠ 0) (hV : V ≠ 0)
    (hdeg : V.natDegree < U.natDegree) (k : ℕ) :
    sturmDegreeMask (C l * U) (C l * V) k = sturmDegreeMask U V k := by
  have hU' : C l * U ≠ 0 := mul_ne_zero (C_ne_zero.mpr hl) hU
  have hV' : C l * V ≠ 0 := mul_ne_zero (C_ne_zero.mpr hl) hV
  have hdeg' : (C l * V).natDegree < (C l * U).natDegree := by
    rwa [natDegree_C_mul hl, natDegree_C_mul hl]
  apply Bool.eq_iff_iff.mpr
  rw [sturmDegreeMask_spec_general hU' hV' hdeg', sturmDegreeMask_spec_general hU hV hdeg,
    sturmSeq_mul_left (C_ne_zero.mpr hl)]
  constructor
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    exact ⟨s, hs, (natDegree_C_mul hl).symm⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨C l * s, List.mem_map_of_mem hs, natDegree_C_mul hl⟩

private theorem mask_true {p q : ℚ[X]} {k : ℕ} (h : sturmDegreeMask p q k = true)
    (hk : k ≠ p.natDegree) : k ≤ q.natDegree ∧ (remainderSylvesterMatrix p q k).det ≠ 0 := by
  unfold sturmDegreeMask at h
  rw [ite_eq_right hk] at h
  by_cases hq : k ≤ q.natDegree
  · rw [ite_eq_left hq] at h
    exact ⟨hq, of_decide_eq_true h⟩
  · rw [ite_eq_right hq] at h
    exact absurd h Bool.false_ne_true

private theorem quotientRow_C_mul {U V : ℚ[X]} {l : ℚ} (hl : l ≠ 0) (hU : U ≠ 0) (hV : V ≠ 0)
    (hdeg : V.natDegree < U.natDegree) {k : ℕ} (hk : sturmDegreeMask U V k = true) :
    quotientRow (C l * U) (C l * V) k = quotientRow U V k := by
  have hn : (C l * U).natDegree = U.natDegree := natDegree_C_mul hl
  have hdeg' : (C l * V).natDegree < (C l * U).natDegree := by
    rwa [natDegree_C_mul hl, natDegree_C_mul hl]
  unfold quotientRow
  rw [hn]
  by_cases hkU : k = U.natDegree
  · rw [ite_eq_left hkU, ite_eq_left hkU, normalize_C_mul hl]
  · rw [ite_eq_right hkU, ite_eq_right hkU]
    obtain ⟨hkV, hdet⟩ := mask_true hk hkU
    have hk' : sturmDegreeMask (C l * U) (C l * V) k = true := by
      rw [mask_C_mul hl hU hV hdeg k]; exact hk
    obtain ⟨hkV', hdet'⟩ := mask_true hk' (by rw [hn]; exact hkU)
    obtain ⟨r, hr, hrk⟩ := (sturmDegreeMask_spec_general hU hV hdeg k).mp hk
    subst hrk
    have e1 := monicRemainder_eq_normalize_of_det_ne hdeg hr hkV hdet
    have hr' : C l * r ∈ sturmSeq (C l * U) (C l * V) := by
      rw [sturmSeq_mul_left (C_ne_zero.mpr hl)]
      exact List.mem_map_of_mem hr
    have hrd : (C l * r).natDegree = r.natDegree := natDegree_C_mul hl
    have e2 := monicRemainder_eq_normalize_of_det_ne hdeg' hr'
      (by rw [hrd]; exact hkV') (by rw [hrd]; exact hdet')
    rw [hrd] at e2
    rw [e2, e1, normalize_C_mul hl]

/-- Scaling both starting polynomials by the same nonzero constant preserves each quotient root. -/
theorem quotientRootAt_C_mul {U V : ℚ[X]} {l : ℚ} (hl : l ≠ 0) (hU : U ≠ 0) (hV : V ≠ 0)
    (hdeg : V.natDegree < U.natDegree) (j : ℕ) :
    quotientRootAt (C l * U) (C l * V) j = quotientRootAt U V j := by
  unfold quotientRootAt
  rw [mask_C_mul hl hU hV hdeg (j + 1), mask_C_mul hl hU hV hdeg j]
  by_cases h : (sturmDegreeMask U V (j + 1) && sturmDegreeMask U V j) = true
  · rw [ite_eq_left h, ite_eq_left h]
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    rw [quotientRow_C_mul hl hU hV hdeg h1, quotientRow_C_mul hl hU hV hdeg h2]
  · rw [ite_eq_right h, ite_eq_right h]

end RelativizedClasses
