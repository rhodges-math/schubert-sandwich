
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.DegreeMask

/-! # Sylvester degree tests when the remainder chain has a common factor -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial

variable {K : Type*} [Field K] [DecidableEq K]

omit [DecidableEq K] in
/-- Removing a common monic factor shifts the candidate degree by exactly its degree. -/
theorem remainderMonicSolution_mul_monic_iff {g p q : K[X]} (hgm : g.Monic)
    (hp : p ≠ 0) (hq : q ≠ 0) {j : ℕ} (hj : g.natDegree ≤ j) (v : K[X] × K[X]) :
    RemainderMonicSolution (g * p) (g * q) j v ↔
      RemainderMonicSolution p q (j - g.natDegree) v := by
  have hg : g ≠ 0 := hgm.ne_zero
  have hp' : (g * p).natDegree - j = p.natDegree - (j - g.natDegree) := by
    rw [natDegree_mul hg hp]
    omega
  have hq' : (g * q).natDegree - j = q.natDegree - (j - g.natDegree) := by
    rw [natDegree_mul hg hq]
    omega
  unfold RemainderMonicSolution
  rw [hp', hq', show v.1 * (g * p) + v.2 * (g * q) = g * (v.1 * p + v.2 * q) by ring]
  have hG : IsMonicOfDegree g g.natDegree := ⟨rfl, hgm⟩
  have hinv : g.natDegree + (j - g.natDegree) = j := by omega
  constructor
  · exact fun h => ⟨h.1, h.2.1, hG.of_mul_left (by simpa only [hinv] using h.2.2)⟩
  · exact fun h => ⟨h.1, h.2.1, by simpa only [hinv] using hG.mul h.2.2⟩

/-- Divide the input polynomials by their normalized gcd to obtain a coprime pair. -/
theorem normalizedCommonFactor {P Q : K[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    let g := normalize (EuclideanDomain.gcd P Q)
    ∃ p q : K[X], g.Monic ∧ g * p = P ∧ g * q = Q ∧ p ≠ 0 ∧ q ≠ 0 ∧ IsCoprime p q := by
  let d := EuclideanDomain.gcd P Q
  let g := normalize d
  let p := P / g
  let q := Q / g
  have hd : d ≠ 0 := fun h => hP (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_left P Q))
  have hgm : g.Monic := monic_normalize hd
  have hg := hgm.ne_zero
  have hp : g * p = P := EuclideanDomain.mul_div_cancel' hg
    ((normalize_associated d).dvd.trans (EuclideanDomain.gcd_dvd_left P Q))
  have hq : g * q = Q := EuclideanDomain.mul_div_cancel' hg
    ((normalize_associated d).dvd.trans (EuclideanDomain.gcd_dvd_right P Q))
  have hpn : p ≠ 0 := fun h => hP (hp.symm.trans (by rw [h, mul_zero]))
  have hqn : q ≠ 0 := fun h => hQ (hq.symm.trans (by rw [h, mul_zero]))
  obtain ⟨u, hu⟩ := associated_normalize d
  change d * (u : K[X]) = g at hu
  have hb : d = P * (EuclideanDomain.gcdA P Q) + Q * (EuclideanDomain.gcdB P Q) :=
    EuclideanDomain.gcd_eq_gcd_ab P Q
  refine ⟨p, q, hgm, hp, hq, hpn, hqn, ?_⟩
  refine ⟨(u : K[X]) * EuclideanDomain.gcdA P Q, (u : K[X]) * EuclideanDomain.gcdB P Q, ?_⟩
  apply mul_left_cancel₀ hg
  calc
    _ = (P * EuclideanDomain.gcdA P Q + Q * EuclideanDomain.gcdB P Q) * (u : K[X]) := by
      rw [← hp, ← hq]
      ring
    _ = g * 1 := by rw [← hb, hu, mul_one]

/-- The truncated matrix detects the degrees in every strict chain,
including chains with a nontrivial common factor. -/
theorem remainderDet_ne_zero_iff_sturmDegree {P Q : K[X]} (hQ : Q ≠ 0)
    (hdeg : Q.natDegree < P.natDegree) {j : ℕ} (hj : j ≤ Q.natDegree) :
    (remainderSylvesterMatrix P Q j).det ≠ 0 ↔ ∃ r ∈ sturmSeq P Q, r.natDegree = j := by
  have hP : P ≠ 0 := fun h => by simp [h] at hdeg
  let g := normalize (EuclideanDomain.gcd P Q)
  obtain ⟨p, q, hgm, hp, hq, hpn, hqn, hc⟩ := normalizedCommonFactor hP hQ
  change g.Monic at hgm
  change g * p = P at hp
  change g * q = Q at hq
  rw [← hp, ← hq] at hdeg ⊢
  rw [← hq] at hj
  rw [natDegree_mul hgm.ne_zero hpn, natDegree_mul hgm.ne_zero hqn] at hdeg
  have hdeg' : q.natDegree < p.natDegree := by omega
  have hchain : sturmSeq (g * p) (g * q) = (sturmSeq p q).map (g * ·) :=
    sturmSeq_mul_left hgm.ne_zero _ _
  have hjp : j < (g * p).natDegree :=
    hj.trans_lt (by rw [natDegree_mul hgm.ne_zero hpn, natDegree_mul hgm.ne_zero hqn]; omega)
  rw [remainderSylvesterMatrix_det_ne_zero_iff hjp hj, hchain]
  by_cases hgt : g.natDegree ≤ j
  · have hlt : j - g.natDegree < p.natDegree := by
      rw [natDegree_mul hgm.ne_zero hpn] at hjp
      omega
    simp_rw [remainderMonicSolution_mul_monic_iff hgm hpn hqn hgt]
    rw [remainderMonicSolution_iff_sturm_degree hqn hdeg' hc hlt]
    constructor
    · rintro ⟨r, hr, h⟩
      refine ⟨g * r, List.mem_map.mpr ⟨r, hr, rfl⟩, ?_⟩
      rw [natDegree_mul hgm.ne_zero (ne_zero_of_mem_sturmSeq hr), h]
      omega
    · rintro ⟨r, hr, h⟩
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
      rw [natDegree_mul hgm.ne_zero (ne_zero_of_mem_sturmSeq hs)] at h
      exact ⟨s, hs, by omega⟩
  · constructor
    · rintro ⟨v, hv, _⟩
      have h := hv.2.2
      rw [show v.1 * (g * p) + v.2 * (g * q) = g * (v.1 * p + v.2 * q) by ring] at h
      have hn : v.1 * p + v.2 * q ≠ 0 := fun he => by
        rw [he, mul_zero] at h
        exact h.monic.ne_zero rfl
      have he := h.natDegree_eq
      rw [natDegree_mul hgm.ne_zero hn] at he
      omega
    · rintro ⟨r, hr, he⟩
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
      rw [natDegree_mul hgm.ne_zero (ne_zero_of_mem_sturmSeq hs)] at he
      omega

/-- Degree flags characterize the entire chain, including its common factor. -/
theorem sturmDegreeMask_spec_general {p q : Polynomial K} (hp : p ≠ 0) (hq : q ≠ 0)
    (hdeg : q.natDegree < p.natDegree) (j : ℕ) :
    sturmDegreeMask p q j = true ↔ ∃ r ∈ sturmSeq p q, r.natDegree = j := by
  by_cases h : j = p.natDegree
  · simp only [sturmDegreeMask, ite_eq_left h, true_iff]
    exact ⟨p, mem_sturmSeq_self hp, h.symm⟩
  by_cases hj : j ≤ q.natDegree
  · simp only [sturmDegreeMask, ite_eq_right h, ite_eq_left hj, decide_eq_true_eq]
    exact remainderDet_ne_zero_iff_sturmDegree hq hdeg hj
  · simp only [sturmDegreeMask, ite_eq_right h, ite_eq_right hj, Bool.false_eq_true, false_iff]
    rintro ⟨r, hr, rfl⟩
    exact (sturmSeq_degree_eq_or_le hp hq hr).elim h hj

/-- The descending degree flags reconstruct the chain's degree list. -/
theorem sturmDegreeList_eq_general {p q : Polynomial K} (hp : p ≠ 0) (hq : q ≠ 0)
    (hdeg : q.natDegree < p.natDegree) :
    sturmDegreeList p q = (sturmSeq p q).map Polynomial.natDegree := by
  have hmask : (sturmDegreeList p q).SortedGT :=
    ((List.sortedLT_range (p.natDegree + 1)).reverse.pairwise.filter _).sortedGT
  have hchain : ((sturmSeq p q).map Polynomial.natDegree).SortedGT :=
    (List.pairwise_map.mpr (sturmSeq_pairwise_degree p q fun _ => hdeg)).sortedGT
  apply hmask.eq_of_mem_iff hchain
  intro j
  simp only [sturmDegreeList, List.mem_filter, List.mem_reverse, List.mem_range, List.mem_map,
    sturmDegreeMask_spec_general hp hq hdeg]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨r, hr, rfl⟩ := h
  rcases sturmSeq_degree_eq_or_le hp hq hr with he | he <;> omega

/-- The same Cramer rows recover the monic chain for a noncoprime pair. -/
theorem sturmNormalizedRows_eq_general {p q : Polynomial K} (hp : p ≠ 0) (hq : q ≠ 0)
    (hdeg : q.natDegree < p.natDegree) :
    sturmNormalizedRows p q = (sturmSeq p q).map normalize := by
  rw [sturmNormalizedRows, sturmDegreeList_eq_general hp hq hdeg, List.map_map]
  apply List.map_congr_left
  intro r hr
  by_cases h : r.natDegree = p.natDegree
  · simp only [Function.comp_apply, ite_eq_left h]
    rw [sturmSeq_eq_head_of_degree_eq hp hq hdeg hr h]
  · have hj := (sturmSeq_degree_eq_or_le hp hq hr).resolve_left h
    simp only [Function.comp_apply, ite_eq_right h]
    exact monicRemainder_eq_normalize_of_det_ne hdeg hr hj
      ((remainderDet_ne_zero_iff_sturmDegree hq hdeg hj).mpr ⟨r, hr, rfl⟩)


/-- The least flagged row is the monic gcd. The zero-second-input branch
requires no Sylvester matrices. -/
noncomputable def determinantPolynomialGcd (p q : K[X]) : K[X] :=
  if q = 0 then normalize p else (sturmNormalizedRows p q).getLast?.getD 1

/-- The determinant construction recovers the normalized Euclidean gcd. -/
theorem determinantPolynomialGcd_eq_normalize {P Q : K[X]} (hP : P ≠ 0)
    (hdeg : Q = 0 ∨ Q.natDegree < P.natDegree) :
    determinantPolynomialGcd P Q = normalize (EuclideanDomain.gcd P Q) := by
  unfold determinantPolynomialGcd
  split_ifs with hQ
  · subst Q
    rw [EuclideanDomain.gcd_zero_right]
  · let g := normalize (EuclideanDomain.gcd P Q)
    obtain ⟨p, q, hgm, hp, hq, hpn, hqn, hc⟩ := normalizedCommonFactor hP hQ
    change g.Monic at hgm
    change g * p = P at hp
    change g * q = Q at hq
    change (sturmNormalizedRows P Q).getLast?.getD 1 = g
    rw [sturmNormalizedRows_eq_general hP hQ (hdeg.resolve_left hQ), ← hp, ← hq,
      sturmSeq_mul_left hgm.ne_zero, List.map_map, List.getLast?_map]
    cases hl : (sturmSeq p q).getLast? with
    | none =>
      exact (hpn (sturmSeq_eq_nil_iff.mp (List.getLast?_eq_none_iff.mp hl))).elim
    | some last =>
      have hu := sturmSeq_last_isUnit hc last hl
      simp [Function.comp_def, normalize_mul, hgm.normalize_eq_self, normalize_eq_one.mpr hu]

end PolynomialSystems
