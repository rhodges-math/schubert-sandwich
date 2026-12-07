import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.Stable.SignTable

/-! # The ordered square subsystem selected by exact rank flags -/

namespace PolynomialSystems

open Matrix

/-- Each finite prefix rank test has an exact mathematical row flag. -/
noncomputable def stableQueryRowFlags {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (i : Fin m) : Bool :=
  @decide (retainQueryRow A i) (Classical.propDecidable _)

/-- Enumerate the retained query rows in increasing order of their original indices. -/
noncomputable def stableQueryRowsEquiv {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) :
    Fin (stableIndices (stableQueryRowFlags A)).length ≃ {i // retainQueryRow A i} :=
  (stableIndicesEquiv (stableQueryRowFlags A)).trans
    (Equiv.subtypeEquivRight fun _ => by simp only [stableQueryRowFlags, decide_eq_true_eq])

/-- An injective query matrix has as many retained rows as columns. -/
theorem stableQueryRows_length_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (hA : Function.Injective A.mulVec) :
    (stableIndices (stableQueryRowFlags A)).length = n := by
  exact (Nat.card_fin _).symm.trans
    ((Nat.card_congr (stableQueryRowsEquiv A)).trans (card_retainQueryRow_eq_columns A hA))

/-- A row containing only zeros cannot increase the rank of a prefix. -/
theorem not_retainQueryRow_of_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (i : Fin m)
    (hi : ∀ j, A i j = 0) : ¬ retainQueryRow A i := by
  rw [retainQueryRow_iff_queryPrefixRank]
  have he : queryPrefixMatrix A i.val = queryPrefixMatrix A (i.val + 1) := by
    ext r c
    by_cases h₀ : r.val < i.val
    · simp only [queryPrefixMatrix, Matrix.of_apply, h₀, h₀.trans (Nat.lt_succ_self _), ite_true]
    · by_cases h₁ : r.val < i.val + 1
      · have h : r = i := Fin.ext (by omega)
        subst r
        simp only [queryPrefixMatrix, Matrix.of_apply, Nat.lt_irrefl, Nat.lt_succ_self,
          ite_false, ite_true, hi]
      · simp only [queryPrefixMatrix, Matrix.of_apply, h₀, h₁, ite_false]
  rw [he]
  exact Nat.lt_irrefl _

/-- An invertible padded matrix only needs to agree with the character table
on the selected rows and occupied columns. -/
noncomputable def compressedSignTableOfOrderedSubsystem
    {X I : Type*} [Fintype I] {m n : ℕ}
    (signs : X → I → SignType) (patterns : Fin m → I → SignType) (queries : Fin m → I → Fin 3)
    (label : X → Fin m) (hLabel : ∀ x, patterns (label x) = signs x)
    (A : Matrix (Fin m) (Fin m) ℚ) (hUnit : IsUnit A)
    (keep : Fin m → Bool) (hKeep : ∀ i, keep i = true ↔ ∃ x, label x = i)
    (hPat : Function.Injective (fun j : {i // keep i = true} => patterns j.val))
    (c : Fin n ≃ {i // keep i = true})
    (e : Fin n ≃ {i // retainQueryRow (A.submatrix id (Subtype.val ∘ c)) i})
    (hEntry : ∀ i j,
      A (e i).val (c j).val = ternaryQueryMatrix queries patterns (e i).val (c j).val) :
    CompressedSignTable signs := by
  let label' := fun x => c.symm ⟨label x, (hKeep (label x)).mpr ⟨x, rfl⟩⟩
  let patterns' := fun i => patterns (c i).val
  let queries' := fun i => queries (e i).val
  refine ⟨n, patterns', queries', label', ?_, ?_, hPat.comp c.injective, ?_⟩
  · intro x
    simpa only [patterns', label', c.apply_symm_apply] using hLabel x
  · intro j
    obtain ⟨x, hx⟩ := (hKeep (c j).val).mp (c j).property
    refine ⟨x, c.injective ?_⟩
    dsimp only [label']
    rw [c.apply_symm_apply]
    exact Subtype.ext hx
  · let B := A.submatrix id (Subtype.val ∘ c)
    have hB := restrictQueryIndices_mulVec_injective A
      (Matrix.mulVec_injective_iff_isUnit.mpr hUnit) keep c
    have hSub : ternaryQueryMatrix queries' patterns' = B.submatrix (Subtype.val ∘ e) id := by
      ext i j
      exact (hEntry i j).symm
    rw [hSub]
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro u v huv
    apply retainQueryRow_mulVec_injective B hB
    funext j
    have he := congrFun huv (e.symm j)
    change (∑ k : Fin n, B (e (e.symm j)).val k * u k) =
      ∑ k : Fin n, B (e (e.symm j)).val k * v k at he
    rw [e.apply_symm_apply] at he
    exact he

end PolynomialSystems
