import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Sparse.TernaryQueries
import Mathlib.Data.Nat.Log

/-! # Logarithmic support after lexicographic row compression -/

namespace PolynomialSystems

open Submodule

variable {m n : ℕ}

/-- The full lexicographic table is used to characterize the retained query rows. -/
def fullLexTernaryQueryMatrix (patterns : Fin n → Fin m → SignType) :
    Matrix (Fin (3 ^ m)) (Fin n) ℚ :=
  ternaryQueryMatrix (FiniteOrdinal.tuple (FiniteOrdinal.fin 3) m).index.symm patterns

/-- A rational query row is retained precisely when it lies outside the span of the preceding
rows. -/
theorem retainQueryRow_iff_not_mem_earlier (A : Matrix (Fin m) (Fin n) ℚ) (i : Fin m) :
    retainQueryRow A i ↔ A.row i ∉ span ℚ (A.row '' {j | j.val < i.val}) := by
  let rows : Set (Fin n → ℚ) := A.row '' {j | j.val < i.val}
  have hnext : A.row '' {j | j.val < i.val + 1} = insert (A.row i) rows := by
    have hindex : {j : Fin m | j.val < i.val + 1} = insert i {j | j.val < i.val} := by
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Fin.ext_iff]
      omega
    rw [hindex, Set.image_insert_eq]
  change Module.finrank ℚ (span ℚ rows) <
    Module.finrank ℚ (span ℚ (A.row '' {j | j.val < i.val + 1})) ↔
      A.row i ∉ span ℚ rows
  rw [hnext]
  constructor
  · intro h hmem
    rw [span_insert_eq_span hmem] at h
    exact (Nat.lt_irrefl _) h
  · intro h
    apply Submodule.finrank_lt_finrank_of_lt
    rw [lt_iff_le_and_ne]
    refine ⟨span_mono (Set.subset_insert _ _), fun heq => h ?_⟩
    rw [heq]
    exact subset_span (Set.mem_insert _ _)

/-- Retaining an indexed row of the full lexicographic query matrix is equivalent to the greedy rule
for its exponent tuple. -/
theorem fullLexTernaryQueryMatrix_retain_iff (patterns : Fin n → Fin m → SignType)
    (e : Fin m → Fin 3) :
    retainQueryRow (fullLexTernaryQueryMatrix patterns)
      ((FiniteOrdinal.tuple (FiniteOrdinal.fin 3) m).index e) ↔
    ternaryGreedyKeeps patterns e := by
  let o := FiniteOrdinal.tuple (FiniteOrdinal.fin 3) m
  refine (retainQueryRow_iff_not_mem_earlier (fullLexTernaryQueryMatrix patterns)
    (show Fin (3 ^ m) from o.index e)).trans ?_
  change (fun j => ternaryCharacter (o.index.symm (o.index e)) (patterns j)) ∉ span ℚ
    ((fun i j => ternaryCharacter (o.index.symm i) (patterns j)) ''
      {i | i.val < (o.index e).val}) ↔ _
  rw [o.index.symm_apply_apply]
  have hrow : (fun i j => ternaryCharacter (o.index.symm i) (patterns j)) ''
      {i | i.val < (o.index e).val} =
      (fun v j => ternaryCharacter v (patterns j)) ''
        {v | ternaryQueryWeight (fun i => (v i).val) < ternaryQueryWeight (fun i =>
          (e i).val)} := by
    ext r
    constructor
    · rintro ⟨i, hi, rfl⟩
      change i.val < (o.index e).val at hi
      refine ⟨o.index.symm i, ?_, rfl⟩
      change ternaryQueryWeight (fun j => (o.index.symm i j).val) <
        ternaryQueryWeight (fun j => (e j).val)
      rw [← ternaryQueryOrdinal_val (o.index.symm i), ← ternaryQueryOrdinal_val e]
      simpa only [o, Equiv.apply_symm_apply] using hi
    · rintro ⟨v, hv, rfl⟩
      change ternaryQueryWeight (fun j => (v j).val) <
        ternaryQueryWeight (fun j => (e j).val) at hv
      refine ⟨o.index v, ?_, ?_⟩
      · change (o.index v).val < (o.index e).val
        simpa only [o, ternaryQueryOrdinal_val] using hv
      · funext j
        exact congrArg (fun u => ternaryCharacter u (patterns j)) (o.index.symm_apply_apply v)
  rw [hrow]
  rfl

/-- Coordinates occupied by a query monomial. -/
def ternaryQuerySupport {I : Type*} [Fintype I] (e : I → Fin 3) : Finset I :=
  Finset.univ.filter (fun i => e i ≠ 0)

/-- The support size of an exponent vector on a disjoint union is the sum of the two support
sizes. -/
theorem ternaryQuerySupport_card_sumElim {I J : Type*} [Fintype I] [Fintype J]
    (e : I → Fin 3) (f : J → Fin 3) :
    (ternaryQuerySupport (Sum.elim e f)).card =
      (ternaryQuerySupport e).card + (ternaryQuerySupport f).card := by
  simp only [ternaryQuerySupport, Finset.card_eq_sum_ones, Finset.sum_filter,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  congr 1

private theorem mem_ternaryQuerySupport_iff {e : Fin m → Fin 3} {i : Fin m} :
    i ∈ ternaryQuerySupport e ↔ e i ≠ 0 := by
  simp [ternaryQuerySupport]

private def supportMask (e : Fin m → Fin 3) (mask : ternaryQuerySupport e → Bool) :
    Fin m → Fin 3 :=
  fun i => if h : i ∈ ternaryQuerySupport e then
    if mask ⟨i, h⟩ then e i else 0
  else 0

private theorem supportMask_le (e : Fin m → Fin 3) (mask : ternaryQuerySupport e → Bool)
    (i : Fin m) : (supportMask e mask i).val ≤ (e i).val := by
  unfold supportMask
  split
  · split <;> simp
  · simp

private theorem supportMask_injective (e : Fin m → Fin 3) :
    Function.Injective (supportMask e) := by
  intro a b h
  funext i
  have hi := mem_ternaryQuerySupport_iff.mp i.property
  have he := congrFun h i.val
  simp only [supportMask, i.property, dite_eq_left, Subtype.eta] at he
  cases ha : a i <;> cases hb : b i
  · rfl
  · simp [ha, hb, eq_comm, hi] at he
  · simp [ha, hb, hi] at he
  · rfl

/-- Every retained row has at least one distinct retained row for each subset of its support. -/
theorem two_pow_support_card_le_rank (patterns : Fin n → Fin m → SignType)
    {e : Fin m → Fin 3} (he : ternaryGreedyKeeps patterns e) :
    2 ^ (ternaryQuerySupport e).card ≤ (fullLexTernaryQueryMatrix patterns).rank := by
  classical
  let A := fullLexTernaryQueryMatrix patterns
  let o := FiniteOrdinal.tuple (FiniteOrdinal.fin 3) m
  let f (mask : ternaryQuerySupport e → Bool) : {i : Fin (3 ^ m) // retainQueryRow A i} :=
    ⟨o.index (supportMask e mask), (fullLexTernaryQueryMatrix_retain_iff patterns _).mpr
      (ternaryGreedyKeeps_downward patterns (supportMask_le e mask) he)⟩
  have hf : Function.Injective f := fun _ _ h =>
    supportMask_injective e (o.index.injective (congrArg Subtype.val h))
  have hcard := Fintype.card_le_of_injective f hf
  have hrank : Fintype.card {i : Fin (3 ^ m) // retainQueryRow A i} = A.rank :=
    Nat.card_eq_fintype_card.symm.trans (card_retainQueryRow A)
  rw [hrank] at hcard
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, A] using hcard

/-- A greedily retained exponent tuple has at most as many support subsets as sign columns. -/
theorem two_pow_support_card_le_columns (patterns : Fin n → Fin m → SignType)
    {e : Fin m → Fin 3} (he : ternaryGreedyKeeps patterns e) :
    2 ^ (ternaryQuerySupport e).card ≤ n := by
  exact (two_pow_support_card_le_rank patterns he).trans
    (by simpa using (fullLexTernaryQueryMatrix patterns).rank_le_card_width)

/-- A greedily retained tuple has support size at most the binary logarithm of the sign-column
count. -/
theorem support_card_le_log2_columns (patterns : Fin n → Fin m → SignType)
    {e : Fin m → Fin 3} (he : ternaryGreedyKeeps patterns e) :
    (ternaryQuerySupport e).card ≤ n.log2 := by
  have h := two_pow_support_card_le_columns patterns he
  have hp : 0 < 2 ^ (ternaryQuerySupport e).card := pow_pos (by decide) _
  exact (Nat.le_log2 (Nat.ne_of_gt (hp.trans_le h))).mpr h

end PolynomialSystems
