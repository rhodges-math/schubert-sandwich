import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSturm.Cofactor
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmVariation

/-! # Tests layer: the Sturm sign list of a strict integer pair, indexed by degree

For a strict pair `(P, Q)` (`Q = 0` or `deg Q < deg P`) every chain row of degree `j < deg P` is
flagged by the integer remainder determinant `D_j`, and its value at an integer point has the sign
of `lc r * D_j * N_j(t)` with `N_j = integerRemainderNumerator P Q j size`. The leading signs are a
parity prefix of local Cramer signs (`TestSturmCofactor`). The resulting degree-indexed slot vector,
with the head row replaced by an arbitrary sign `h`, has the variation of `h :: tail`.
-/

namespace PolynomialSystems

open Polynomial RelativizedClasses
open scoped Polynomial BigOperators

private abbrev rat := Int.castRingHom ℚ

/-- A chain row below the head has degree `j`. -/
noncomputable def sturmFlag (P Q : ℤ[X]) (size j : ℕ) : Bool :=
  decide (j ≤ Q.natDegree ∧ (integerRemainderFrame P Q j size).det ≠ 0)

/-- Some chain row (head included) has degree `j`. -/
noncomputable def sturmMask (P Q : ℤ[X]) (size j : ℕ) : Bool :=
  decide (j = P.natDegree) || sturmFlag P Q size j

/-- The next flagged degree above `j` (the predecessor row's degree). -/
noncomputable def sturmNextAbove (P Q : ℤ[X]) (size j : ℕ) : ℕ :=
  open Classical in
  if h : ∃ m, j < m ∧ sturmMask P Q size m = true then Nat.find h else P.natDegree

/-- Sign of the Cramer word at the second cofactor's top coordinate. -/
noncomputable def sturmCramerNeg (P Q : ℤ[X]) (size j m : ℕ) : Bool :=
  decide ((remainderCramerWordMatrix P Q j ((Q.natDegree - j) + (P.natDegree - j))
    ((Q.natDegree - j) + (P.natDegree - m)) size).det < 0)

/-- Sign of the system determinant. -/
noncomputable def sturmDetNeg (P Q : ℤ[X]) (size j : ℕ) : Bool :=
  decide ((integerRemainderFrame P Q j size).det < 0)

/-- The sign of the ratio of the leading coefficients of a flagged row and its predecessor. -/
noncomputable def sturmStepNeg (P Q : ℤ[X]) (size j : ℕ) : Bool :=
  sturmFlag P Q size j &&
    (decide (P.leadingCoeff < 0) ^^ sturmCramerNeg P Q size j (sturmNextAbove P Q size j) ^^
      sturmDetNeg P Q size j)

/-- The number of negative steps strictly above `j` (inside `range N`). -/
noncomputable def sturmCountAbove (P Q : ℤ[X]) (size N j : ℕ) : ℕ :=
  ((Finset.range N).filter (fun m => j < m ∧ sturmStepNeg P Q size m = true)).card

/-- The leading sign of the row of degree `j`, as a parity prefix. -/
noncomputable def sturmLeadNeg (P Q : ℤ[X]) (size N j : ℕ) : Bool :=
  decide (P.leadingCoeff < 0) ^^ decide (sturmCountAbove P Q size N j % 2 = 1) ^^
    sturmStepNeg P Q size j

/-- The optional sign of `lead * N(t) / D` from the sign data. -/
def sturmValueSign (value : ℤ) (flip : Bool) : Option Bool :=
  if value = 0 then none else some (decide (0 < value) ^^ flip)

/-- The slot of degree `j`: the head sign at `deg P`, a flagged row's sign, or nothing. -/
noncomputable def sturmSlotSign (P Q : ℤ[X]) (size N : ℕ) (h : Option Bool) (value : ℕ → ℤ)
    (j : ℕ) : Option Bool :=
  if j = P.natDegree then h
  else if sturmFlag P Q size j then
    sturmValueSign (value j) (sturmLeadNeg P Q size N j ^^ sturmDetNeg P Q size j)
  else none

/-! ## Elementary list facts -/

/-- Filtering by a mask before selecting present signs agrees with dropping absent masked
entries. -/
theorem filterMap_id_filter_map {α : Type*} (L : List α) (m : α → Bool) (F : α → Option Bool) :
    ((L.filter m).map F).filterMap id = (L.map (fun j => if m j then F j else none)).filterMap
      id := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    by_cases hx : m x = true
    · simp only [List.filter_cons, hx, ite_true, List.map_cons, List.filterMap_cons, ih]
    · rw [List.filter_cons_of_neg hx, List.map_cons, List.filterMap_cons_none (by simp [hx])]
      exact ih

/-- Listing values at decreasing indices is mapping over the reversed index list. -/
theorem ofFn_rev_eq_map {α : Type*} (N : ℕ) (f : ℕ → α) :
    List.ofFn (fun i : Fin N => f (N - 1 - i.val)) = (List.range N).reverse.map f := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_reverse, List.getElem_range,
      List.length_range]

/-- Sign bookkeeping for `lead * v / D`. -/
theorem orderedEvaluationSign_mul_div {lead v D : ℚ} (hl : lead ≠ 0) (hD : D ≠ 0) :
    orderedEvaluationSign (lead * (v / D)) =
      if v = 0 then none else some (decide (0 < v) ^^ (decide (lead < 0) ^^ decide (D < 0))) := by
  by_cases hv : v = 0
  · simp [hv, orderedEvaluationSign]
  rw [ite_eq_right hv]
  have hx : lead * (v / D) ≠ 0 := mul_ne_zero hl (div_ne_zero hv hD)
  rcases lt_or_gt_of_ne hl with h1 | h1 <;> rcases lt_or_gt_of_ne hv with h2 | h2 <;>
    rcases lt_or_gt_of_ne hD with h3 | h3
  all_goals first
    | rw [orderedEvaluationSign_pos (by
        first
        | exact mul_pos_of_neg_of_neg h1 (div_neg_of_neg_of_pos h2 h3)
        | exact mul_pos_of_neg_of_neg h1 (div_neg_of_pos_of_neg h2 h3)
        | exact mul_pos h1 (div_pos_of_neg_of_neg h2 h3)
        | exact mul_pos h1 (div_pos h2 h3))]
      simp [h1, h2, h3, not_lt.mpr h1.le, not_lt.mpr h2.le, not_lt.mpr h3.le]
    | rw [orderedEvaluationSign_neg (by
        first
        | exact mul_neg_of_neg_of_pos h1 (div_pos_of_neg_of_neg h2 h3)
        | exact mul_neg_of_neg_of_pos h1 (div_pos h2 h3)
        | exact mul_neg_of_pos_of_neg h1 (div_neg_of_neg_of_pos h2 h3)
        | exact mul_neg_of_pos_of_neg h1 (div_neg_of_pos_of_neg h2 h3))]
      simp [h1, h2, h3, not_lt.mpr h1.le, not_lt.mpr h2.le, not_lt.mpr h3.le]

/-- Sign of a product relation `C * x * y = D * p` in parity form. -/
theorem neg_of_cramer_relation {C x y D p : ℚ} (hC : C ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hD : D ≠ 0) (hp : p ≠ 0) (h : C * x * y = D * p) :
    decide (x < 0) = (decide (y < 0) ^^ decide (C < 0) ^^ decide (D < 0) ^^ decide (p < 0)) := by
  have hs := congrArg SignType.sign h
  simp only [sign_mul] at hs
  rcases lt_or_gt_of_ne hC with h1 | h1 <;> rcases lt_or_gt_of_ne hx with h2 | h2 <;>
    rcases lt_or_gt_of_ne hy with h3 | h3 <;> rcases lt_or_gt_of_ne hD with h4 | h4 <;>
    rcases lt_or_gt_of_ne hp with h5 | h5 <;>
    simp [sign_neg, sign_pos, h1, h2, h3, h4, h5, not_lt.mpr h1.le, not_lt.mpr h2.le,
      not_lt.mpr h3.le, not_lt.mpr h4.le, not_lt.mpr h5.le] at hs ⊢

/-! ## The chain facts -/

section Chain

variable {P Q : ℤ[X]} {size : ℕ}

/-- A flagged remainder degree cannot exceed the second polynomial's degree. -/
theorem sturmFlag_le (h : sturmFlag P Q size j = true) : j ≤ Q.natDegree := by
  simp only [sturmFlag, decide_eq_true_eq] at h
  exact h.1

/-- For `Q = 0` and `deg P > 0` the system at degree `0` is singular. -/
theorem sturmFlag_zero_right (hP : 0 < P.natDegree) (hs : P.natDegree ≤ size) (j : ℕ) :
    sturmFlag P 0 size j = false := by
  unfold sturmFlag
  rw [decide_eq_false_iff_not]
  rintro ⟨hj, hne⟩
  rw [natDegree_zero] at hj
  have hj0 : j = 0 := Nat.le_zero.mp hj
  subst hj0
  let Pq := P.map rat
  have inj : Function.Injective rat := Int.cast_injective
  have dP : Pq.natDegree = P.natDegree := natDegree_map_eq_of_injective inj P
  have hz : (Polynomial.map rat (0 : ℤ[X])) = 0 := Polynomial.map_zero _
  have hcount : remainderCoefficientCount Pq (Polynomial.map rat 0) 0 ≤ size := by
    simp only [remainderCoefficientCount, hz, natDegree_zero, Nat.sub_self, zero_add,
      Nat.sub_zero, dP]
    exact hs
  have hs' := (integerRemainderFrame_det_ne_zero_iff P 0 0 size hcount).mp hne
  rw [hz] at hs'
  have hjP : 0 < Pq.natDegree := by rw [dP]; exact hP
  obtain ⟨v, hv, _⟩ := (remainderSylvesterMatrix_det_ne_zero_iff hjP (by simp)).mp hs'
  have h1 : v.1 = 0 := by
    by_contra h0
    have := hv.1
    rw [degree_eq_natDegree h0] at this
    simp at this
  have hm := hv.2.2
  rw [h1, zero_mul, mul_zero, add_zero] at hm
  exact hm.ne_zero rfl

end Chain

end PolynomialSystems
