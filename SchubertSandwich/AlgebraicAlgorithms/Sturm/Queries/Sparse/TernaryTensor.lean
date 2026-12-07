import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Sparse.TernarySupport

/-! # Stable row selection for lexicographic tensor query families -/

namespace PolynomialSystems

open Submodule

variable {m n l r : ℕ} {X : Type*}

private def retainedThrough (A : Matrix (Fin m) (Fin l) ℚ) (b : ℕ) : Set (Fin m) :=
  {i | retainQueryRow A i ∧ i.val ≤ b}

private theorem queryRow_mem_span_retainedThrough (A : Matrix (Fin m) (Fin l) ℚ)
    (i : Fin m) : A.row i ∈ span ℚ (A.row '' retainedThrough A i.val) := by
  induction hi : i.val using Nat.strong_induction_on generalizing i with
  | h k ih =>
    by_cases h : retainQueryRow A i
    · exact subset_span ⟨i, ⟨h, hi.le⟩, rfl⟩
    · have hs : A.row i ∈ span ℚ (A.row '' {j | j.val < i.val}) := by
        by_contra hn
        exact h ((retainQueryRow_iff_not_mem_earlier A i).mpr hn)
      refine (span_le.mpr ?_ : _ ≤ span ℚ (A.row '' retainedThrough A k)) hs
      rintro _ ⟨j, hj, rfl⟩
      change j.val < i.val at hj
      have hjSpan := ih j.val (hi ▸ hj) j rfl
      apply span_mono (Set.image_mono ?_) hjSpan
      intro a ha
      exact ⟨ha.1, ha.2.trans (hj.le.trans hi.le)⟩

private theorem queryRow_mem_span_retainedEarlier (A : Matrix (Fin m) (Fin l) ℚ)
    (i : Fin m) (h : ¬ retainQueryRow A i) :
    A.row i ∈ span ℚ (A.row '' {j | retainQueryRow A j ∧ j.val < i.val}) := by
  have hrow := queryRow_mem_span_retainedThrough A i
  apply span_mono (Set.image_mono ?_) hrow
  intro j hj
  refine ⟨hj.1, lt_of_le_of_ne hj.2 ?_⟩
  intro he
  exact h (Fin.ext he ▸ hj.1)

/-- Order of product query rows, with the right index as the low radix. -/
def tensorQueryEarlier (a b : Fin m × Fin n) : Prop :=
  a.1.val < b.1.val ∨ a.1 = b.1 ∧ a.2.val < b.2.val

/-- An index no later in either coordinate than an earlier tensor query is itself earlier. -/
theorem tensorQueryEarlier_of_coord_le {a v b : Fin m × Fin n}
    (hl : a.1.val ≤ v.1.val) (hr : a.2.val ≤ v.2.val)
    (h : tensorQueryEarlier v b) : tensorQueryEarlier a b := by
  rcases h with h | ⟨hEq, h⟩
  · exact Or.inl (hl.trans_lt h)
  · rw [hEq] at hl
    obtain hlt | he := lt_or_eq_of_le hl
    · exact Or.inl hlt
    · exact Or.inr ⟨Fin.ext he, hr.trans_lt h⟩

/-- Evaluated products on the joint columns, including correlated columns. -/
def tensorQueryEvaluations (A : Matrix (Fin m) (Fin l) ℚ)
    (B : Matrix (Fin n) (Fin r) ℚ) (a : X → Fin l) (b : X → Fin r)
    (p : Fin m × Fin n) : X → ℚ :=
  fun x => A p.1 (a x) * B p.2 (b x)

private def tensorQueryLeftLinear (a : X → Fin l) (t : X → ℚ) :
    (Fin l → ℚ) →ₗ[ℚ] (X → ℚ) where
  toFun v x := v (a x) * t x
  map_add' f g := by funext x; exact add_mul _ _ _
  map_smul' k f := by funext x; exact mul_assoc _ _ _

private theorem tensorQuery_mem_span_products
    (A : Matrix (Fin m) (Fin l) ℚ) (B : Matrix (Fin n) (Fin r) ℚ)
    (a : X → Fin l) (b : X → Fin r) {p : Fin m × Fin n}
    {S : Set (Fin m)} {T : Set (Fin n)} {U : Set (Fin m × Fin n)}
    (hp : A.row p.1 ∈ span ℚ (A.row '' S))
    (hq : B.row p.2 ∈ span ℚ (B.row '' T))
    (hU : ∀ i ∈ S, ∀ j ∈ T, (i, j) ∈ U) :
    tensorQueryEvaluations A B a b p ∈ span ℚ (tensorQueryEvaluations A B a b '' U) := by
  let N := span ℚ (tensorQueryEvaluations A B a b '' U)
  let L := tensorQueryLeftLinear a (B.row p.2 ∘ b)
  have hL : L (A.row p.1) ∈ (span ℚ (A.row '' S)).map L := ⟨_, hp, rfl⟩
  rw [Submodule.map_span] at hL
  refine (span_le.mpr ?_ : _ ≤ N) hL
  rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
  let R := tensorQueryLeftLinear b (A.row i ∘ a)
  have hR : R (B.row p.2) ∈ (span ℚ (B.row '' T)).map R := ⟨_, hq, rfl⟩
  rw [Submodule.map_span] at hR
  suffices hr : R (B.row p.2) ∈ N by
    have e : L (A.row i) = R (B.row p.2) := by funext x; exact mul_comm _ _
    change L (A.row i) ∈ N
    rw [e]
    exact hr
  refine (span_le.mpr ?_ : _ ≤ N) hR
  rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
  apply subset_span
  refine ⟨(i, j), hU i hi j hj, ?_⟩
  funext x
  exact mul_comm _ _

/-- Rows omitted by either child do not change any full lexicographic prefix span. -/
theorem tensorQuery_earlier_span_eq_retained
    (A : Matrix (Fin m) (Fin l) ℚ) (B : Matrix (Fin n) (Fin r) ℚ)
    (a : X → Fin l) (b : X → Fin r) (p : Fin m × Fin n) :
    span ℚ (tensorQueryEvaluations A B a b '' {v | tensorQueryEarlier v p}) =
      span ℚ (tensorQueryEvaluations A B a b ''
        {v | tensorQueryEarlier v p ∧ retainQueryRow A v.1 ∧ retainQueryRow B v.2}) := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    refine tensorQuery_mem_span_products A B a b
      (queryRow_mem_span_retainedThrough A v.1) (queryRow_mem_span_retainedThrough B v.2) ?_
    intro i hi j hj
    exact ⟨tensorQueryEarlier_of_coord_le hi.2 hj.2 hv, hi.1, hj.1⟩
  · exact span_mono (Set.image_mono fun _ hv => hv.1)

/-- Lexicographic greedy selection on a tensor agrees with selection after discarding
the omitted rows of both children. -/
theorem tensorQuery_full_keep_iff
    (A : Matrix (Fin m) (Fin l) ℚ) (B : Matrix (Fin n) (Fin r) ℚ)
    (a : X → Fin l) (b : X → Fin r) (p : Fin m × Fin n) :
    tensorQueryEvaluations A B a b p ∉
        span ℚ (tensorQueryEvaluations A B a b '' {v | tensorQueryEarlier v p}) ↔
      retainQueryRow A p.1 ∧ retainQueryRow B p.2 ∧
        tensorQueryEvaluations A B a b p ∉
          span ℚ (tensorQueryEvaluations A B a b ''
            {v | tensorQueryEarlier v p ∧ retainQueryRow A v.1 ∧ retainQueryRow B v.2}) := by
  rw [tensorQuery_earlier_span_eq_retained]
  refine ⟨fun h => ⟨?_, ?_, h⟩, fun h => h.2.2⟩
  · by_contra hA
    apply h
    refine tensorQuery_mem_span_products A B a b (queryRow_mem_span_retainedEarlier A p.1 hA)
      (queryRow_mem_span_retainedThrough B p.2) ?_
    intro i hi j hj
    exact ⟨Or.inl hi.2, hi.1, hj.1⟩
  · by_contra hB
    apply h
    refine tensorQuery_mem_span_products A B a b (queryRow_mem_span_retainedThrough A p.1)
      (queryRow_mem_span_retainedEarlier B p.2 hB) ?_
    intro i hi j hj
    obtain hlt | he := lt_or_eq_of_le hi.2
    · exact ⟨Or.inl hlt, hi.1, hj.1⟩
    · exact ⟨Or.inr ⟨Fin.ext he, hj.2⟩, hi.1, hj.1⟩

end PolynomialSystems
