import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSturm.Slots

/-! # Tests layer: the degree-indexed slot vector has the Sturm variation -/

namespace PolynomialSystems

open Polynomial RelativizedClasses
open scoped Polynomial BigOperators

private abbrev rat := Int.castRingHom ℚ

section Main

variable {P Q : ℤ[X]} {size : ℕ}

private theorem natDegree_rat (p : ℤ[X]) : (p.map rat).natDegree = p.natDegree :=
  natDegree_map_eq_of_injective Int.cast_injective p

private theorem map_rat_ne_zero {p : ℤ[X]} (hp : p ≠ 0) : p.map rat ≠ 0 :=
  (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hp

private theorem leadingCoeff_rat (p : ℤ[X]) : (p.map rat).leadingCoeff = (p.leadingCoeff : ℚ) :=
  leadingCoeff_map_of_injective Int.cast_injective p

/-- The determinant-derived mask agrees with the rational Sturm chain's degree mask. -/
theorem sturmMask_eq_degreeMask (_hQ : Q ≠ 0) (hlt : Q.natDegree < P.natDegree)
    (hs : P.natDegree + Q.natDegree ≤ size) (m : ℕ) :
    sturmMask P Q size m = sturmDegreeMask (P.map rat) (Q.map rat) m := by
  unfold sturmMask sturmFlag sturmDegreeMask
  rw [natDegree_rat, natDegree_rat]
  by_cases hm : m = P.natDegree
  · simp [hm]
  · rw [ite_eq_right hm]
    simp only [hm, decide_false, Bool.false_or]
    by_cases hb : m ≤ Q.natDegree
    · rw [ite_eq_left hb]
      have hcount : remainderCoefficientCount (P.map rat) (Q.map rat) m ≤ size := by
        unfold remainderCoefficientCount; rw [natDegree_rat, natDegree_rat]; omega
      apply decide_eq_decide.mpr
      rw [← integerRemainderFrame_det_ne_zero_iff P Q m size hcount]
      exact ⟨fun h => h.2, fun h => ⟨hb, h⟩⟩
    · rw [ite_eq_right hb]
      simp [hb]

/-- The mask marks exactly the degrees of the chain rows. -/
theorem sturmMask_iff (hP : P ≠ 0) (hdeg : Q = 0 ∨ Q.natDegree < P.natDegree)
    (hs : P.natDegree + Q.natDegree ≤ size) (m : ℕ) :
    sturmMask P Q size m = true ↔ ∃ s ∈ sturmSeq (P.map rat) (Q.map rat), s.natDegree = m := by
  have hPq := map_rat_ne_zero hP
  by_cases hQ : Q = 0
  · subst hQ
    rw [Polynomial.map_zero, sturmSeq_zero_right, ite_eq_right hPq]
    simp only [List.mem_singleton, exists_eq_left, natDegree_rat]
    unfold sturmMask
    rcases Nat.eq_zero_or_pos P.natDegree with h0 | h0
    · constructor
      · intro h
        rcases Bool.or_eq_true_iff.mp h with h | h
        · exact (of_decide_eq_true h).symm
        · have := sturmFlag_le h
          rw [natDegree_zero] at this
          omega
      · intro h
        simp [h]
    · rw [sturmFlag_zero_right h0 (by simpa using hs)]
      simp [eq_comm]
  · have hlt := hdeg.resolve_left hQ
    have hQq := map_rat_ne_zero hQ
    have hlt' : (Q.map rat).natDegree < (P.map rat).natDegree := by
      rw [natDegree_rat, natDegree_rat]; exact hlt
    rw [sturmMask_eq_degreeMask hQ hlt hs]
    exact sturmDegreeMask_spec_general hPq hQq hlt' m

/-- Each rational Sturm row has degree at most the head polynomial degree. -/
theorem sturmSeq_rows_le (hP : P ≠ 0) (hdeg : Q = 0 ∨ Q.natDegree < P.natDegree) :
    ∀ s ∈ sturmSeq (P.map rat) (Q.map rat), s.natDegree ≤ P.natDegree := by
  have hPq := map_rat_ne_zero hP
  by_cases hQ : Q = 0
  · subst hQ
    rw [Polynomial.map_zero, sturmSeq_zero_right, ite_eq_right hPq]
    intro s hs
    rw [List.mem_singleton.mp hs, natDegree_rat]
  · have hlt := hdeg.resolve_left hQ
    intro s hs
    rcases sturmSeq_degree_eq_or_le hPq (map_rat_ne_zero hQ) hs with h | h
    · rw [h, natDegree_rat]
    · rw [natDegree_rat] at h; omega

/-- The rational Sturm chain's row degrees strictly decrease. -/
theorem sturmSeq_rat_pairwise (hdeg : Q = 0 ∨ Q.natDegree < P.natDegree) :
    (sturmSeq (P.map rat) (Q.map rat)).Pairwise (fun s t => t.natDegree < s.natDegree) := by
  apply sturmSeq_pairwise_degree
  intro hQq
  have hQ : Q ≠ 0 := by rintro rfl; exact hQq (Polynomial.map_zero _)
  rw [natDegree_rat, natDegree_rat]
  exact hdeg.resolve_left hQ

/-- The degree list of the chain is the filtered reversed range. -/
theorem sturm_degree_list (hP : P ≠ 0) (hdeg : Q = 0 ∨ Q.natDegree < P.natDegree)
    (hs : P.natDegree + Q.natDegree ≤ size) {N : ℕ} (hN : P.natDegree < N) :
    (sturmSeq (P.map rat) (Q.map rat)).map natDegree =
      (List.range N).reverse.filter (sturmMask P Q size) := by
  have h1 : ((sturmSeq (P.map rat) (Q.map rat)).map natDegree).SortedGT :=
    (List.pairwise_map.mpr (sturmSeq_rat_pairwise hdeg)).sortedGT
  have h2 : ((List.range N).reverse.filter (sturmMask P Q size)).SortedGT :=
    ((List.sortedLT_range N).reverse.pairwise.filter _).sortedGT
  apply h1.eq_of_mem_iff h2
  intro m
  simp only [List.mem_map, List.mem_filter, List.mem_reverse, List.mem_range,
    sturmMask_iff hP hdeg hs]
  constructor
  · rintro ⟨s, hs', rfl⟩
    exact ⟨(sturmSeq_rows_le hP hdeg s hs').trans_lt hN, s, hs', rfl⟩
  · rintro ⟨_, h⟩
    exact h

/-- No row lies strictly between two consecutive rows. -/
theorem consecutive_rows_gap {pre suf : List ℚ[X]} {r' r : ℚ[X]}
    (hpair : (pre ++ r' :: r :: suf).Pairwise (fun s t => t.natDegree < s.natDegree))
    {s : ℚ[X]} (hs : s ∈ pre ++ r' :: r :: suf) :
    s.natDegree ≤ r.natDegree ∨ r'.natDegree ≤ s.natDegree := by
  rw [List.pairwise_append] at hpair
  obtain ⟨_, hmid, hcross⟩ := hpair
  rcases List.mem_append.mp hs with h | h
  · exact Or.inr (hcross s h r' (List.mem_cons_self)).le
  · rcases List.mem_cons.mp h with rfl | h
    · exact Or.inr le_rfl
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl le_rfl
      · simp only [List.pairwise_cons] at hmid
        exact Or.inl (hmid.2.1 s h).le

/-- A negative step flag can only occur at a present remainder row. -/
theorem sturmStepNeg_flag {m : ℕ} (h : sturmStepNeg P Q size m = true) :
    sturmFlag P Q size m = true := by
  unfold sturmStepNeg at h
  exact (Bool.and_eq_true _ _ |>.mp h).1

/-- A negative step flag marks a degree in the full row mask. -/
theorem sturmStepNeg_mask {m : ℕ} (h : sturmStepNeg P Q size m = true) :
    sturmMask P Q size m = true := by
  unfold sturmMask
  rw [sturmStepNeg_flag h, Bool.or_true]

/-- Adding one when a flag is true toggles the parity exactly on that flag. -/
theorem parity_add_ite (c : ℕ) (x : Bool) :
    decide ((c + if x = true then 1 else 0) % 2 = 1) = (decide (c % 2 = 1) ^^ x) := by
  rcases Nat.mod_two_eq_zero_or_one c with h | h <;> cases x <;> simp [h, Nat.add_mod]

/-- The leading signs along the chain are the parity prefixes. -/
theorem sturmLeadNeg_chain (hP : P ≠ 0) (hQ : Q ≠ 0) (hlt : Q.natDegree < P.natDegree)
    (hs : P.natDegree + Q.natDegree ≤ size) {N : ℕ} (hN : P.natDegree < N) :
    ∀ i (hi : i < (sturmSeq (P.map rat) (Q.map rat)).length),
      sturmLeadNeg P Q size N ((sturmSeq (P.map rat) (Q.map rat))[i]).natDegree =
        decide (((sturmSeq (P.map rat) (Q.map rat))[i]).leadingCoeff < 0) := by
  have hPq := map_rat_ne_zero hP
  have hdeg : Q = 0 ∨ Q.natDegree < P.natDegree := Or.inr hlt
  have hstepLe : ∀ m, sturmStepNeg P Q size m = true → m ≤ Q.natDegree :=
    fun m h => sturmFlag_le (sturmStepNeg_flag h)
  intro i
  induction i with
  | zero =>
    intro hi
    have h0 : (sturmSeq (P.map rat) (Q.map rat))[0] = P.map rat := by
      simp only [sturmSeq_cons hPq, List.getElem_cons_zero]
    rw [h0, natDegree_rat, leadingCoeff_rat]
    have hcount : sturmCountAbove P Q size N P.natDegree = 0 := by
      unfold sturmCountAbove
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro m _ ⟨h1, h2⟩
      have := hstepLe m h2
      omega
    have hsa : sturmStepNeg P Q size P.natDegree = false := by
      cases h : sturmStepNeg P Q size P.natDegree
      · rfl
      · have := hstepLe _ h; omega
    unfold sturmLeadNeg
    rw [hcount, hsa]
    simp [Int.cast_lt_zero]
  | succ i ih =>
    intro hi
    have hi' : i < (sturmSeq (P.map rat) (Q.map rat)).length := by omega
    specialize ih hi'
    set rows := sturmSeq (P.map rat) (Q.map rat) with hrows
    set r' := rows[i] with hr'def
    set r := rows[i + 1] with hrdef
    have hsplit : rows = rows.take i ++ r' :: r :: rows.drop (i + 2) := by
      have e := (rows.take_append_drop i).symm
      rw [List.drop_eq_getElem_cons hi', List.drop_eq_getElem_cons hi] at e
      exact e
    obtain ⟨hjQ, hjr, hr'P, hD, hrel⟩ := sturmRow_cramer_relation hQ hlt size hs hsplit
    have hpair := sturmSeq_rat_pairwise hdeg (P := P) (Q := Q)
    rw [← hrows, hsplit] at hpair
    have hr'mem : r' ∈ rows := List.getElem_mem hi'
    have hrmem : r ∈ rows := List.getElem_mem hi
    -- the predecessor degree
    have hnext : sturmNextAbove P Q size r.natDegree = r'.natDegree := by
      unfold sturmNextAbove
      have hex : ∃ m, r.natDegree < m ∧ sturmMask P Q size m = true :=
        ⟨r'.natDegree, hjr, (sturmMask_iff hP hdeg hs _).mpr ⟨r', hr'mem, rfl⟩⟩
      rw [dite_eq_left hex, Nat.find_eq_iff]
      refine ⟨⟨hjr, (sturmMask_iff hP hdeg hs _).mpr ⟨r', hr'mem, rfl⟩⟩, ?_⟩
      rintro n hn ⟨h1, h2⟩
      obtain ⟨s, hsm, rfl⟩ := (sturmMask_iff hP hdeg hs _).mp h2
      rw [← hrows, hsplit] at hsm
      rcases consecutive_rows_gap hpair hsm with h | h <;> omega
    -- no step strictly between
    have hbetween : ∀ m, r.natDegree < m → m < r'.natDegree → sturmStepNeg P Q size m = false := by
      intro m h1 h2
      cases h : sturmStepNeg P Q size m
      · rfl
      · obtain ⟨s, hsm, rfl⟩ := (sturmMask_iff hP hdeg hs _).mp (sturmStepNeg_mask h)
        rw [← hrows, hsplit] at hsm
        rcases consecutive_rows_gap hpair hsm with h' | h' <;> omega
    have hr'N : r'.natDegree < N := hr'P.trans_lt hN
    have hcount : sturmCountAbove P Q size N r.natDegree =
        sturmCountAbove P Q size N r'.natDegree +
          if sturmStepNeg P Q size r'.natDegree = true then 1 else 0 := by
      unfold sturmCountAbove
      have hsplitF : (Finset.range N).filter
            (fun m => r.natDegree < m ∧ sturmStepNeg P Q size m = true) =
          (Finset.range N).filter (fun m => r'.natDegree < m ∧ sturmStepNeg P Q size m = true) ∪
            (Finset.range N).filter (fun m => m = r'.natDegree ∧ sturmStepNeg P Q size m
              = true) := by
        rw [← Finset.filter_or]
        apply Finset.filter_congr
        intro m _
        constructor
        · rintro ⟨h1, h2⟩
          rcases lt_trichotomy m r'.natDegree with h3 | h3 | h3
          · rw [hbetween m h1 h3] at h2; exact absurd h2 (by simp)
          · exact Or.inr ⟨h3, h2⟩
          · exact Or.inl ⟨h3, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨hjr.trans h1, h2⟩
          · exact ⟨h1 ▸ hjr, h2⟩
      rw [hsplitF, Finset.card_union_of_disjoint]
      · congr 1
        by_cases hS : sturmStepNeg P Q size r'.natDegree = true
        · rw [ite_eq_left hS]
          rw [Finset.card_eq_one]
          refine ⟨r'.natDegree, ?_⟩
          ext m
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
          constructor
          · rintro ⟨_, h, _⟩; exact h
          · rintro rfl; exact ⟨hr'N, rfl, hS⟩
        · rw [ite_eq_right hS, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro m _ ⟨rfl, h⟩
          exact hS h
      · rw [Finset.disjoint_filter]
        rintro m _ ⟨h1, _⟩ ⟨h2, _⟩
        omega
    -- the local step at `r`
    have hflag : sturmFlag P Q size r.natDegree = true := by
      unfold sturmFlag
      exact decide_eq_true ⟨hjQ, hD⟩
    have hstep : sturmStepNeg P Q size r.natDegree =
        (decide (P.leadingCoeff < 0) ^^ sturmCramerNeg P Q size r.natDegree r'.natDegree ^^
          sturmDetNeg P Q size r.natDegree) := by
      unfold sturmStepNeg
      rw [hflag, hnext, Bool.true_and]
    -- the sign relation
    have hr0 : r.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_mem_sturmSeq hrmem)
    have hr'0 : r'.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_mem_sturmSeq hr'mem)
    have hD' : ((integerRemainderFrame P Q r.natDegree size).det : ℚ) ≠ 0 := by exact_mod_cast hD
    have hP' : (P.leadingCoeff : ℚ) ≠ 0 := by exact_mod_cast leadingCoeff_ne_zero.mpr hP
    set Cw := (remainderCramerWordMatrix P Q r.natDegree
      ((Q.natDegree - r.natDegree) + (P.natDegree - r.natDegree))
      ((Q.natDegree - r.natDegree) + (P.natDegree - r'.natDegree)) size).det with hCw
    have hC : (Cw : ℚ) ≠ 0 := by
      intro hz
      rw [hz, zero_mul, zero_mul] at hrel
      exact mul_ne_zero hD' hP' hrel.symm
    have hneg := neg_of_cramer_relation hC hr0 hr'0 hD' hP' hrel
    simp only [Int.cast_lt_zero] at hneg
    rw [hneg, ← ih]
    unfold sturmLeadNeg
    rw [hstep, hcount, parity_add_ite]
    unfold sturmCramerNeg sturmDetNeg
    rw [← hCw]
    generalize decide (P.leadingCoeff < 0) = x1
    generalize decide (sturmCountAbove P Q size N r'.natDegree % 2 = 1) = x2
    generalize sturmStepNeg P Q size r'.natDegree = x3
    generalize decide (Cw < 0) = x4
    generalize decide ((integerRemainderFrame P Q r.natDegree size).det < 0) = x5
    cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> rfl

end Main

end PolynomialSystems
