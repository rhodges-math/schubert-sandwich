import SchubertSandwich.AlgebraicAlgorithms.Algebra.Remainder.Certificates
import SchubertSandwich.PolynomialSystems.Elimination.SturmChain

/-! # Finding the degrees of a signed remainder chain by parallel coefficient systems -/

namespace PolynomialSystems

open Polynomial

variable {K : Type*} [Field K] [DecidableEq K]

private theorem sturmSeq_natDegree_le (p q : Polynomial K) :
    ∀ r ∈ sturmSeq p q, (q ≠ 0 → q.natDegree < p.natDegree) → r.natDegree ≤ p.natDegree := by
  induction p, q using sturmSeq.induct
  next q => simp
  next p q hp ih =>
    intro r hr hdeg
    rw [sturmSeq_cons hp, List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact le_rfl
    · by_cases hq : q = 0
      · simp [hq] at hr
      · exact (ih r hr (fun hn => natDegree_lt_natDegree hn (degree_mod_lt (-p) hq))).trans
          (hdeg hq).le

/-- After the initial degree reduction, the degrees in a signed remainder sequence
are strictly decreasing. -/
theorem sturmSeq_pairwise_degree (p q : Polynomial K) :
    (q ≠ 0 → q.natDegree < p.natDegree) →
      (sturmSeq p q).Pairwise (fun s t => t.natDegree < s.natDegree) := by
  induction p, q using sturmSeq.induct
  next q => simp
  next p q hp ih =>
    intro hdeg
    rw [sturmSeq_cons hp, List.pairwise_cons]
    by_cases hq : q = 0
    · simp [hq]
    · have htail : (-p) % q ≠ 0 → ((-p) % q).natDegree < q.natDegree :=
        fun hn => natDegree_lt_natDegree hn (degree_mod_lt (-p) hq)
      exact ⟨fun r hr => (sturmSeq_natDegree_le q _ r hr htail).trans_lt (hdeg hq), ih htail⟩

/-- Apart from the initial polynomial, each remainder degree is bounded by
the second polynomial's degree. -/
theorem sturmSeq_degree_eq_or_le {p q r : Polynomial K} (hp : p ≠ 0) (hq : q ≠ 0)
    (hr : r ∈ sturmSeq p q) : r.natDegree = p.natDegree ∨ r.natDegree ≤ q.natDegree := by
  rw [sturmSeq_cons hp, List.mem_cons] at hr
  rcases hr with rfl | htail
  · exact Or.inl rfl
  · exact Or.inr (sturmSeq_natDegree_le q _ r htail fun hn =>
      natDegree_lt_natDegree hn (degree_mod_lt (-p) hq))

/-- The initial degree belongs only to the first polynomial. -/
theorem sturmSeq_eq_head_of_degree_eq {p q r : Polynomial K} (hp : p ≠ 0) (hq : q ≠ 0)
    (hdeg : q.natDegree < p.natDegree) (hr : r ∈ sturmSeq p q)
    (hd : r.natDegree = p.natDegree) : r = p := by
  rw [sturmSeq_cons hp, List.mem_cons] at hr
  rcases hr with h | htail
  · exact h
  · have he := sturmSeq_natDegree_le q _ r htail fun hn =>
      natDegree_lt_natDegree hn (degree_mod_lt (-p) hq)
    omega

private theorem RemainderPair.monicSolution_iff {P Q : Polynomial K} (p q : Polynomial K) :
    RemainderPair P Q p q → q ≠ 0 → q.natDegree < p.natDegree → IsCoprime p q →
      ∀ j < p.natDegree, (∃! v, RemainderMonicSolution P Q j v) ↔
        ∃ r ∈ sturmSeq q ((-p) % q), r.natDegree = j := by
  induction p, q using sturmSeq.induct
  next q => simp
  next p q hp ih =>
    intro C hq hdeg hcop j hj
    by_cases hjq : j < q.natDegree
    · have hc := isCoprime_sturm_step hcop
      have hn : (-p) % q ≠ 0 := by
        intro hz
        have hunit : IsUnit q := isCoprime_zero_right.mp (hz ▸ hc)
        have hdeg0 : q.degree = 0 := isUnit_iff_degree_eq_zero.mp hunit
        have hzero : q.natDegree = 0 := natDegree_eq_zero_iff_degree_le_zero.mpr hdeg0.le
        omega
      have hR := ih (C.advance hp hq hdeg) hn
        (natDegree_lt_natDegree hn (degree_mod_lt (-p) hq)) hc j hjq
      rw [hR, sturmSeq_cons hq]
      constructor
      · rintro ⟨r, hr, he⟩
        exact ⟨r, List.mem_cons_of_mem _ hr, he⟩
      · rintro ⟨r, hr, he⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · omega
        · exact ⟨r, hr, he⟩
    · have hr : (∃ r ∈ sturmSeq q ((-p) % q), r.natDegree = j) ↔ q.natDegree = j := by
        constructor
        · rintro ⟨r, hr, he⟩
          have hle := sturmSeq_natDegree_le _ _ r hr
            (fun hn => natDegree_lt_natDegree hn (degree_mod_lt (-p) hq))
          omega
        · exact fun h => ⟨q, mem_sturmSeq_self hq, h⟩
      rw [hr]
      have hb := C.degree_bounds hj
      have hp' : C.a * P + C.b * Q ≠ 0 := by rwa [C.older]
      have hq' : C.c * P + C.d * Q ≠ 0 := by rwa [C.current]
      have hpd : (C.a * P + C.b * Q).natDegree + C.d.natDegree = P.natDegree := by
        rw [C.older]
        exact C.right_degree
      have hj' : j < (C.a * P + C.b * Q).natDegree := by rwa [C.older]
      by_cases he : q.natDegree = j
      · have hqd : (C.c * P + C.d * Q).natDegree = j := by rwa [C.current]
        refine ⟨fun _ => he, fun _ => ?_⟩
        obtain ⟨v, hv, _⟩ := remainderMonicSolution_exists hq' hqd hb.1 hb.2
        exact ⟨v, hv, fun w hw => remainderMonicSolution_unique C.determinant
          hp' hq' C.right_ne hpd C.right_growth hqd hj' hw hv⟩
      · have hl : (C.c * P + C.d * Q).natDegree < j := by rw [C.current]; omega
        exact ⟨fun h => (remainderMonicSolution_not_unique C.right_ne hl hb.1 hb.2 h).elim,
          fun h => (he h).elim⟩

/-- Each candidate degree below the first polynomial is a signed remainder
degree exactly when its monic coefficient system has a unique solution. -/
theorem remainderMonicSolution_iff_sturm_degree {p q : Polynomial K} {j : ℕ}
    (hq : q ≠ 0) (hdeg : q.natDegree < p.natDegree) (hcop : IsCoprime p q) (hj : j < p.natDegree) :
    (∃! v, RemainderMonicSolution p q j v) ↔ ∃ r ∈ sturmSeq p q, r.natDegree = j := by
  have hp : p ≠ 0 := fun hz => by simp [hz] at hj
  rw [RemainderPair.monicSolution_iff p q (RemainderPair.initial p q) hq hdeg hcop j hj,
    sturmSeq_cons hp]
  constructor
  · rintro ⟨r, hr, he⟩
    exact ⟨r, List.mem_cons_of_mem _ hr, he⟩
  · rintro ⟨r, hr, he⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · omega
    · exact ⟨r, hr, he⟩

private theorem RemainderPair.exists_of_mem_tail {P Q : Polynomial K} (p q : Polynomial K) :
    RemainderPair P Q p q → q.natDegree < p.natDegree →
      ∀ r ∈ sturmSeq q ((-p) % q),
        ∃ m, r.natDegree < m.natDegree ∧ m ≠ 0 ∧ Nonempty (RemainderPair P Q m r) := by
  induction p, q using sturmSeq.induct
  next q => simp
  next p q hp ih =>
    intro A hdeg r hr
    have hq : q ≠ 0 := fun hz => by simp [hz] at hr
    rw [sturmSeq_cons hq, List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact ⟨p, hdeg, hp, ⟨A⟩⟩
    · have hrem : (-p) % q ≠ 0 := fun hz => by simp [hz] at hr
      exact ih (A.advance hp hq hdeg) (natDegree_lt_natDegree hrem (degree_mod_lt (-p) hq)) r hr

/-- A solution to the equations at a remainder degree returns the monic
normalization of that remainder. -/
theorem remainderMonicSolution_eq_normalize {p q r : Polynomial K} {j : ℕ}
    (hdeg : q.natDegree < p.natDegree) (hr : r ∈ sturmSeq p q) (hrj : r.natDegree = j)
    (hj : j < p.natDegree) {v : Polynomial K × Polynomial K}
    (hv : RemainderMonicSolution p q j v) : v.1 * p + v.2 * q = normalize r := by
  have hp : p ≠ 0 := fun hz => by simp [hz] at hj
  have hn := ne_zero_of_mem_sturmSeq hr
  rw [sturmSeq_cons hp, List.mem_cons] at hr
  rcases hr with hr | hr
  · have he := congrArg Polynomial.natDegree hr
    omega
  · obtain ⟨m, hm, hmn, ⟨A⟩⟩ :=
      RemainderPair.exists_of_mem_tail p q (RemainderPair.initial p q) hdeg r hr
    have hjm : j < m.natDegree := hrj ▸ hm
    obtain ⟨hc, hd⟩ := A.degree_bounds hjm
    have hcur : A.c * p + A.d * q ≠ 0 := by rwa [A.current]
    have hdeg' : (A.c * p + A.d * q).natDegree = j := by rwa [A.current]
    obtain ⟨w, hw, hwval⟩ := remainderMonicSolution_exists hcur hdeg' hc hd
    have hne : A.a * p + A.b * q ≠ 0 := by rwa [A.older]
    have he : (A.a * p + A.b * q).natDegree + A.d.natDegree = p.natDegree := by
      rw [A.older]
      exact A.right_degree
    have hlt : j < (A.a * p + A.b * q).natDegree := by rwa [A.older]
    have h := remainderMonicSolution_unique A.determinant hne hcur A.right_ne he A.right_growth
      hdeg' hlt hv hw
    rw [h, hwval, A.current, normalize_apply, coe_normUnit_of_ne_zero hn]

end PolynomialSystems
