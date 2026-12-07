import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSturm.SlotsMain
import SchubertSandwich.AlgebraicAlgorithms.Neff.Roots.SturmLeadingSigns

/-! # Tests layer: the slot formula for the Sturm variation of a strict integer pair -/

namespace PolynomialSystems

open Polynomial RelativizedClasses
open scoped Polynomial BigOperators

private abbrev rat := Int.castRingHom ℚ

section Final

variable {P Q : ℤ[X]} {size : ℕ}

private theorem eval_rat (p : ℤ[X]) (t : ℤ) : (p.map rat).eval (t : ℚ) = ((p.eval t : ℤ) : ℚ) := by
  rw [eval_map]
  exact Polynomial.eval₂_hom (Int.castRingHom ℚ) t

/-- A row below the head has the sign recorded in its slot. -/
theorem sturm_row_slot (hP : P ≠ 0) (hQ : Q ≠ 0) (hlt : Q.natDegree < P.natDegree)
    (hs : P.natDegree + Q.natDegree ≤ size) {N : ℕ} (hN : P.natDegree < N)
    (t : ℤ) (value : ℕ → ℤ)
    (hv : ∀ j ≤ Q.natDegree, value j = (integerRemainderNumerator P Q j size).eval t)
    (i : ℕ) (hi : i + 1 < (sturmSeq (P.map rat) (Q.map rat)).length) :
    let r := (sturmSeq (P.map rat) (Q.map rat))[i + 1]
    sturmValueSign (value r.natDegree)
        (sturmLeadNeg P Q size N r.natDegree ^^ sturmDetNeg P Q size r.natDegree) =
      orderedEvaluationSign (r.eval (t : ℚ)) := by
  intro r
  set rows := sturmSeq (P.map rat) (Q.map rat) with hrows
  have hi' : i < rows.length := by omega
  have hsplit : rows = rows.take i ++ rows[i] :: r :: rows.drop (i + 2) := by
    have e := (rows.take_append_drop i).symm
    rw [List.drop_eq_getElem_cons hi', List.drop_eq_getElem_cons hi] at e
    exact e
  obtain ⟨hjQ, _, _, hD, _⟩ := sturmRow_cramer_relation hQ hlt size hs hsplit
  have hlead := sturmLeadNeg_chain hP hQ hlt hs hN (i + 1) hi
  change sturmLeadNeg P Q size N r.natDegree = decide (r.leadingCoeff < 0) at hlead
  have hrmem : r ∈ rows := List.getElem_mem hi
  have hr0 : r ≠ 0 := ne_zero_of_mem_sturmSeq hrmem
  have inj : Function.Injective rat := Int.cast_injective
  have dP : (P.map rat).natDegree = P.natDegree := natDegree_map_eq_of_injective inj P
  have dQ : (Q.map rat).natDegree = Q.natDegree := natDegree_map_eq_of_injective inj Q
  have hlt' : (Q.map rat).natDegree < (P.map rat).natDegree := by rw [dP, dQ]; exact hlt
  have hcount : remainderCoefficientCount (P.map rat) (Q.map rat) r.natDegree ≤ size := by
    unfold remainderCoefficientCount; rw [dP, dQ]; omega
  have hsylv : (remainderSylvesterMatrix (P.map rat) (Q.map rat) r.natDegree).det ≠ 0 :=
    (integerRemainderFrame_det_ne_zero_iff P Q r.natDegree size hcount).mp hD
  have hmap := integerRemainderNumerator_map P Q r.natDegree size hcount hsylv
  rw [monicRemainder_eq_normalize_of_det_ne hlt' hrmem (dQ ▸ hjQ) hsylv,
    remainderCramerWordMatrix_denominator P Q r.natDegree size hcount,
    ← integerRemainderFrame_det P Q r.natDegree size hcount] at hmap
  set D := (integerRemainderFrame P Q r.natDegree size).det with hDdef
  set Nr := integerRemainderNumerator P Q r.natDegree size with hNr
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have hNt : ((Nr.eval t : ℤ) : ℚ) = (D : ℚ) * (normalize r).eval (t : ℚ) := by
    rw [← eval_rat, hmap, eval_mul, eval_C]
  have hrt : r.eval (t : ℚ) = r.leadingCoeff * (((Nr.eval t : ℤ) : ℚ) / D) := by
    rw [hNt, mul_div_cancel_left₀ _ hD']
    conv_lhs => rw [polynomial_eq_leadingCoeff_mul_normalize hr0]
    rw [eval_mul, eval_C]
  rw [hrt, orderedEvaluationSign_mul_div (leadingCoeff_ne_zero.mpr hr0) hD', hv _ hjQ,
    ← hNr, hlead]
  unfold sturmValueSign sturmDetNeg
  rw [← hDdef]
  simp only [Int.cast_eq_zero, Int.cast_pos, Int.cast_lt_zero]

/-- **Slot formula.** For a strict pair, the variation of `h` followed by the chain below the head
is the variation of the degree-indexed slot vector (degrees `N - 1, …, 0`). -/
theorem sturmSlot_variation (hP : P ≠ 0) (hdeg : Q = 0 ∨ Q.natDegree < P.natDegree)
    (hs : P.natDegree + Q.natDegree ≤ size) {N : ℕ} (hN : P.natDegree < N)
    (h : Option Bool) (t : ℤ) (value : ℕ → ℤ)
    (hv : ∀ j ≤ Q.natDegree, value j = (integerRemainderNumerator P Q j size).eval t) :
    signVariation (h :: (orderedSturmSignList (P.map rat) (Q.map rat) (t : ℚ)).tail) =
      signVariation (List.ofFn (fun i : Fin N => sturmSlotSign P Q size N h value (N - 1 -
        i.val))) := by
  have hPq : P.map rat ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hP
  set rows := sturmSeq (P.map rat) (Q.map rat) with hrows
  let F : ℕ → Option Bool := fun j => if j = P.natDegree then h
    else sturmValueSign (value j) (sturmLeadNeg P Q size N j ^^ sturmDetNeg P Q size j)
  have hslot : sturmSlotSign P Q size N h value =
      fun j => if sturmMask P Q size j then F j else none := by
    funext j
    unfold sturmSlotSign sturmMask
    by_cases hj : j = P.natDegree
    · simp [hj, F]
    · simp [hj, F]
  have htail : ∀ r ∈ rows.tail, F r.natDegree = orderedEvaluationSign (r.eval (t : ℚ)) := by
    intro r hr
    by_cases hQ : Q = 0
    · subst hQ
      rw [hrows, Polynomial.map_zero, sturmSeq_zero_right, ite_eq_right hPq] at hr
      simp at hr
    · have hlt := hdeg.resolve_left hQ
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
      rw [List.length_tail] at hi
      have hi1 : i + 1 < rows.length := by omega
      have hpair := sturmSeq_rat_pairwise hdeg (P := P) (Q := Q)
      rw [← hrows] at hpair
      have he : rows.tail[i] = rows[i + 1] := List.getElem_tail ..
      rw [he]
      have hne : rows[i + 1].natDegree ≠ P.natDegree := by
        have h0 : rows[0] = P.map rat := by
          simp only [hrows, sturmSeq_cons hPq, List.getElem_cons_zero]
        have := List.pairwise_iff_getElem.mp hpair 0 (i + 1) (by omega) hi1 (by omega)
        rw [h0] at this
        rw [natDegree_map_eq_of_injective Int.cast_injective] at this
        omega
      simp only [F, ite_eq_right hne]
      exact sturm_row_slot hP hQ hlt hs hN t value hv i hi1
  unfold signVariation
  congr 1
  rw [ofFn_rev_eq_map N (sturmSlotSign P Q size N h value), hslot, ← filterMap_id_filter_map,
    ← sturm_degree_list hP hdeg hs hN, List.map_map]
  have hcons : rows = P.map rat :: rows.tail := by
    rw [hrows, sturmSeq_cons hPq]; rfl
  unfold orderedSturmSignList
  rw [← hrows]
  conv_rhs => rw [hcons]
  have htl : ∀ f : ℚ[X] → Option Bool, (rows.map f).tail = rows.tail.map f := fun f => by
    rw [hcons]; rfl
  rw [List.map_cons, htl]
  have hF : (F ∘ natDegree) (P.map rat) = h := by
    have e : (P.map rat).natDegree = P.natDegree :=
      natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective P
    simp only [Function.comp_apply, F, e, ite_true]
  rw [hF]
  congr 2
  exact (List.map_congr_left (fun r hr => (htail r hr))).symm

end Final

end PolynomialSystems
