import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Construction.TensorOrder
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.Stable.TensorMerge
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.Construction.TensorMoments
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Construction.Extend

/-! # The retained table records the lexicographic query basis -/

namespace PolynomialSystems

open Matrix RelativizedClasses

variable {X I J : Type*} [Fintype I] [Fintype J]

/-- Changing coordinate names leaves a table's rows and query matrix unchanged. -/
noncomputable def CompressedSignTable.recoveryReindex {s : X → I → SignType}
    (T : CompressedSignTable s) (E : J ≃ I) : CompressedSignTable (fun x => s x ∘ E) where
  size := T.size
  pattern i := T.pattern i ∘ E
  query i := T.query i ∘ E
  label := T.label
  label_spec x := congrArg (· ∘ E) (T.label_spec x)
  label_surjective := T.label_surjective
  pattern_injective := by
    intro i j h
    apply T.pattern_injective
    funext k
    obtain ⟨j, rfl⟩ := E.surjective k
    exact congrFun h j
  query_unit := by
    have hQ : ternaryQueryMatrix (fun i => T.query i ∘ E) (fun j => T.pattern j ∘ E) =
        ternaryQueryMatrix T.query T.pattern := by
      ext i j
      change (∏ k, (signedInteger (T.pattern j (E k)) : ℚ) ^ (T.query i (E k)).val) =
        ∏ k, (signedInteger (T.pattern j k) : ℚ) ^ (T.query i k).val
      exact Equiv.prod_comp E (fun k : I => (signedInteger (T.pattern j k) : ℚ) ^ (T.query i k).val)
    rw [hQ]
    exact T.query_unit

/-- The retained queries are exactly the rows that increase lexicographic prefix rank, in order. -/
structure RecoveryLexTable {k : ℕ} {s : X → Fin k → SignType} (T : CompressedSignTable s)
    : Prop where
  increasing : StrictMono (fun i => (FiniteOrdinal.tuple (FiniteOrdinal.fin 3) k).index (T.query i))
  range (u : Fin (3 ^ k)) : retainQueryRow (fullLexTernaryQueryMatrix T.pattern) u ↔
    ∃ j, (FiniteOrdinal.tuple (FiniteOrdinal.fin 3) k).index (T.query j) = u

/-- Every query in a lexicographic recovery table is kept by the greedy ternary rule. -/
theorem RecoveryLexTable.query_kept {k : ℕ} {s : X → Fin k → SignType} {T : CompressedSignTable s}
    (h : RecoveryLexTable T) (i : Fin T.size) : ternaryGreedyKeeps T.pattern (T.query i) :=
  (fullLexTernaryQueryMatrix_retain_iff _ _).mp ((h.range _).mpr ⟨i, rfl⟩)

/-- The greedy rule keeps an exponent vector exactly when it appears among the table's queries. -/
theorem RecoveryLexTable.query_exists {k : ℕ} {s : X → Fin k → SignType} {T : CompressedSignTable s}
    (h : RecoveryLexTable T) (e : Fin k → Fin 3) :
    ternaryGreedyKeeps T.pattern e ↔ ∃ i, T.query i = e := by
  let o := FiniteOrdinal.tuple (FiniteOrdinal.fin 3) k
  refine (fullLexTernaryQueryMatrix_retain_iff T.pattern e).symm.trans ((h.range (o.index
    e)).trans ?_)
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, (FiniteOrdinal.tuple (FiniteOrdinal.fin 3) k).index.injective hi⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, rfl⟩

/-- The paired candidate support fits the common Tarski bank, even if the last subtree is padded. -/
theorem recoveryLexTensor_supported {k s D : ℕ} {u v : X → Fin k → SignType}
    (L : CompressedSignTable u) (R : CompressedSignTable v)
    (hL : RecoveryLexTable L) (hR : RecoveryLexTable R)
    (hl : L.size ≤ D) (hr : R.size ≤ D) (first : ℕ) (a : Fin L.size) (b : Fin R.size) :
    (ternaryQuerySupport (recoveryExtendPower (m := s) first (ternaryQueryAppend (L.query a)
      (R.query b)))).card
      ≤ sparseSturmSupport D := by
  exact (recoveryExtendPower_support_le first _).trans
    (ternarySupport_append_le_sparseBound L.pattern R.pattern hl hr
      (hL.query_kept a) (hR.query_kept b))

end PolynomialSystems
