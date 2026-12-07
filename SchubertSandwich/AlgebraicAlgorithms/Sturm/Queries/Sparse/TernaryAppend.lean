import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Sparse.TernaryTensor
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Sparse.Budget

/-! # The full ternary row order is the row-major tensor order -/

namespace PolynomialSystems

open Submodule

variable {m n : ℕ} {α : Type*}

/-- Concatenate two vectors using the left block first. -/
def ternaryQueryAppend (left : Fin m → α) (right : Fin n → α) : Fin (m + n) → α :=
  Sum.elim left right ∘ (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n)).symm

/-- Concatenating exponent vectors adds their support sizes. -/
theorem ternaryQuerySupport_card_append (e : Fin m → Fin 3) (f : Fin n → Fin 3) :
    (ternaryQuerySupport (ternaryQueryAppend e f)).card =
      (ternaryQuerySupport e).card + (ternaryQuerySupport f).card := by
  let join : Fin (m + n) ≃ Fin m ⊕ Fin n := finSumFinEquiv.symm
  let h : ↥(ternaryQuerySupport (ternaryQueryAppend e f)) ≃
      ↥(ternaryQuerySupport (Sum.elim e f)) :=
    join.subtypeEquiv (fun i => by
      change i ∈ Finset.univ.filter (fun j => Sum.elim e f (join j) ≠ 0) ↔
        join i ∈ Finset.univ.filter (fun j => Sum.elim e f j ≠ 0)
      constructor
      · intro hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      · intro hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
  exact (by simpa only [Fintype.card_coe] using Fintype.card_congr h :
    (ternaryQuerySupport (ternaryQueryAppend e f)).card =
      (ternaryQuerySupport (Sum.elim e f)).card).trans (ternaryQuerySupport_card_sumElim e f)

/-- The common sparse Sturm word fits the product of any two retained child queries. -/
theorem ternarySupport_append_le_sparseBound
    {l r D : ℕ} (L : Fin l → Fin m → SignType) (R : Fin r → Fin n → SignType)
    (hl : l ≤ D) (hr : r ≤ D) {e : Fin m → Fin 3} {f : Fin n → Fin 3}
    (he : ternaryGreedyKeeps L e) (hf : ternaryGreedyKeeps R f) :
    (ternaryQuerySupport (ternaryQueryAppend e f)).card ≤ sparseSturmSupport D := by
  rw [ternaryQuerySupport_card_append, sparseSturmSupport, Nat.two_mul]
  have cap {c : ℕ} (hc : c ≤ D) : c.log2 ≤ max 1 (Nat.log 2 D) := by
    rw [Nat.log2_eq_log_two]
    exact (Nat.log_mono_right hc).trans (le_max_right _ _)
  exact Nat.add_le_add ((support_card_le_log2_columns L he).trans (cap hl))
    ((support_card_le_log2_columns R hf).trans (cap hr))

private theorem ternaryQueryAppend_split (v : Fin (m + n) → α) :
    ternaryQueryAppend (v ∘ Fin.castAdd n) (v ∘ Fin.natAdd m) = v := by
  funext k
  obtain ⟨j, rfl⟩ := (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n)).surjective k
  cases j <;> simp [ternaryQueryAppend]

/-- The ternary character of concatenated exponents and signs is the product of the two component
characters. -/
theorem ternaryCharacter_append (e : Fin m → Fin 3) (f : Fin n → Fin 3)
    (s : Fin m → SignType) (t : Fin n → SignType) :
    ternaryCharacter (ternaryQueryAppend e f) (ternaryQueryAppend s t) =
      ternaryCharacter e s * ternaryCharacter f t := by
  unfold ternaryCharacter
  rw [← Equiv.prod_comp (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n))]
  simp only [ternaryQueryAppend, Function.comp_apply, Equiv.symm_apply_apply,
    Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]

/-- The ordinal of concatenated queries places the first query before the second in base three. -/
theorem ternaryQueryOrdinal_append (e : Fin m → Fin 3) (f : Fin n → Fin 3) :
    ((FiniteOrdinal.tuple (FiniteOrdinal.fin 3) (m + n)).index
      (ternaryQueryAppend e f)).val =
      ((FiniteOrdinal.tuple (FiniteOrdinal.fin 3) m).index e).val * 3 ^ n +
      ((FiniteOrdinal.tuple (FiniteOrdinal.fin 3) n).index f).val := by
  simp only [ternaryQueryOrdinal_val, ternaryQueryWeight]
  rw [← Equiv.sum_comp (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n)),
    Fintype.sum_sum_type, Finset.sum_mul]
  simp only [ternaryQueryAppend, Function.comp_apply, finSumFinEquiv_apply_left,
    finSumFinEquiv_apply_right,
    finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
    Sum.elim_inl, Sum.elim_inr, Fin.val_castAdd, Fin.val_natAdd]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    have h : m + n - 1 - i.val = m - 1 - i.val + n := by omega
    rw [h, pow_add, Nat.mul_assoc]
  · apply Finset.sum_congr rfl
    intro i _
    have h : m + n - 1 - (m + i.val) = n - 1 - i.val := by omega
    rw [h]

/-- The tensor query order is numerical order on the row-major pair index. -/
theorem tensorQueryEarlier_iff_radix_lt (a b : Fin m × Fin n) :
    tensorQueryEarlier a b ↔ a.1.val * n + a.2.val < b.1.val * n + b.2.val := by
  constructor
  · rintro (h | ⟨he, h⟩)
    · have hmul := Nat.mul_le_mul_right n (Nat.succ_le_of_lt h)
      have ha := a.2.isLt
      rw [Nat.succ_mul] at hmul
      omega
    · rw [he]
      exact Nat.add_lt_add_left h _
  · intro h
    obtain hlt | he | hgt := lt_trichotomy a.1.val b.1.val
    · exact Or.inl hlt
    · have e : a.1 = b.1 := Fin.ext he
      rw [e] at h
      exact Or.inr ⟨e, Nat.lt_of_add_lt_add_left h⟩
    · have hmul := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hgt)
      have hb := b.2.isLt
      rw [Nat.succ_mul] at hmul
      omega

/-- Full ternary greedy selection on a joint sign family agrees with selection among
the ordered tensor of the two child bases. -/
theorem ternaryGreedyKeeps_append_iff
    {l r q : ℕ} (L : Fin l → Fin m → SignType) (R : Fin r → Fin n → SignType)
    (a : Fin q → Fin l) (b : Fin q → Fin r) (e : Fin m → Fin 3) (f : Fin n → Fin 3) :
    let oL := FiniteOrdinal.tuple (FiniteOrdinal.fin 3) m
    let oR := FiniteOrdinal.tuple (FiniteOrdinal.fin 3) n
    let A := fullLexTernaryQueryMatrix L
    let B := fullLexTernaryQueryMatrix R
    let p : Fin (3 ^ m) × Fin (3 ^ n) := (oL.index e, oR.index f)
    let rows := tensorQueryEvaluations A B a b
    ternaryGreedyKeeps (fun j => ternaryQueryAppend (L (a j)) (R (b j)))
        (ternaryQueryAppend e f) ↔
      ternaryGreedyKeeps L e ∧ ternaryGreedyKeeps R f ∧
        rows p ∉ span ℚ (rows ''
          {v | tensorQueryEarlier v p ∧ retainQueryRow A v.1 ∧ retainQueryRow B v.2}) := by
  intro oL oR A B p rows
  let joint := fun j => ternaryQueryAppend (L (a j)) (R (b j))
  let o := FiniteOrdinal.tuple (FiniteOrdinal.fin 3) (m + n)
  let C := fullLexTernaryQueryMatrix joint
  let lift (v : Fin (3 ^ m) × Fin (3 ^ n)) :=
    o.index (ternaryQueryAppend (oL.index.symm v.1) (oR.index.symm v.2))
  have hLift : lift p = o.index (ternaryQueryAppend e f) := by
    simp only [lift, p, Equiv.symm_apply_apply]
  have hOrd (v : Fin (3 ^ m) × Fin (3 ^ n)) :
      (lift v).val = v.1.val * 3 ^ n + v.2.val := by
    have h := ternaryQueryOrdinal_append (oL.index.symm v.1) (oR.index.symm v.2)
    change (lift v).val =
      (oL.index (oL.index.symm v.1)).val * 3 ^ n + (oR.index (oR.index.symm v.2)).val at h
    rw [oL.index.apply_symm_apply v.1, oR.index.apply_symm_apply v.2] at h
    exact h
  have hSurj : Function.Surjective lift := by
    intro j
    let s := o.index.symm j
    refine ⟨(oL.index (s ∘ Fin.castAdd n), oR.index (s ∘ Fin.natAdd m)), ?_⟩
    simp only [lift, Equiv.symm_apply_apply, ternaryQueryAppend_split, s, Equiv.apply_symm_apply]
  have hRow (v : Fin (3 ^ m) × Fin (3 ^ n)) : C.row (lift v) = rows v := by
    funext j
    change ternaryCharacter (o.index.symm (lift v)) (joint j) =
      ternaryCharacter (oL.index.symm v.1) (L (a j)) *
        ternaryCharacter (oR.index.symm v.2) (R (b j))
    simp only [lift, Equiv.symm_apply_apply, joint, ternaryCharacter_append]
  have hEarlier : C.row '' {j | j.val < (lift p).val} =
      rows '' {v | tensorQueryEarlier v p} := by
    ext g
    constructor
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨v, rfl⟩ := hSurj j
      refine ⟨v, (tensorQueryEarlier_iff_radix_lt v p).mpr ?_, (hRow v).symm⟩
      change (lift v).val < (lift p).val at hj
      rwa [hOrd v, hOrd p] at hj
    · rintro ⟨v, hv, rfl⟩
      refine ⟨lift v, ?_, hRow v⟩
      change (lift v).val < (lift p).val
      rw [hOrd v, hOrd p]
      exact (tensorQueryEarlier_iff_radix_lt v p).mp hv
  refine (fullLexTernaryQueryMatrix_retain_iff joint _).symm.trans ?_
  change retainQueryRow C (o.index (ternaryQueryAppend e f)) ↔ _
  rw [← hLift]
  refine (retainQueryRow_iff_not_mem_earlier C (lift p)).trans ?_
  rw [hRow, hEarlier]
  exact (tensorQuery_full_keep_iff A B a b p).trans
    (and_congr (fullLexTernaryQueryMatrix_retain_iff L e)
      (and_congr (fullLexTernaryQueryMatrix_retain_iff R f) Iff.rfl))

end PolynomialSystems
