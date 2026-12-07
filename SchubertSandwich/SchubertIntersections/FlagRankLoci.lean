import SchubertSandwich.SchubertIntersections.CompactFlags
import SchubertSandwich.SchubertIntersections.ForMathlib.MatrixRank

/-!
# Closed rank conditions on pairs of complex flags

The dimension of the sum of two flag steps is the rank of a matrix obtained
by concatenating initial columns of their unitary frames. Matrix rank bounds
therefore descend through the open quotient maps to closed loci of flags.

## Main definitions

* `joinedInitialColumns` concatenates initial columns of two matrices.

## Main results

* `isClosed_setOf_flag_sup_finrank_le` gives closed relative-position rank bounds.
* `isClosed_setOf_flag_inf_finrank_ge` gives closed intersection-dimension bounds.
-/

noncomputable section

namespace SchubertIntersections

open Schubert.Geometry FlagVarieties

universe u

/-- The initial columns of two matrices, placed side by side. -/
def joinedInitialColumns {R : Type u} {n : ℕ} (i j : Fin (n + 1))
    (M N : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin i.val ⊕ Fin j.val) R :=
  fun r c => Sum.elim
    (fun a => M r (Fin.castLE (Nat.le_of_lt_succ i.isLt) a))
    (fun b => N r (Fin.castLE (Nat.le_of_lt_succ j.isLt) b)) c

/-- Initial columns span the image of the corresponding initial coordinate space. -/
theorem span_initialColumns {K : Type u} [Field K] {n : ℕ} (i : Fin (n + 1))
    (M : Matrix (Fin n) (Fin n) K) :
    Submodule.span K (Set.range (fun a : Fin i.val =>
      M.col (Fin.castLE (Nat.le_of_lt_succ i.isLt) a))) =
        (stdSpan K n i.val).map (Matrix.toLin' M) := by
  rw [stdSpan, Submodule.map_span, Set.image_image]
  congr 1
  ext v
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨Fin.castLE (Nat.le_of_lt_succ i.isLt) a, a.isLt, ?_⟩
    simp only [Matrix.toLin'_apply, Pi.basisFun_apply, Matrix.mulVec_single_one]
  · rintro ⟨a, ha, rfl⟩
    refine ⟨⟨a.val, ha⟩, ?_⟩
    simp only [Matrix.toLin'_apply, Pi.basisFun_apply, Matrix.mulVec_single_one]
    rfl

/-- The joined-column rank is the dimension of the sum of the two initial column spans. -/
theorem joinedInitialColumns_rank {K : Type u} [Field K] {n : ℕ} (i j : Fin (n + 1))
    (M N : Matrix (Fin n) (Fin n) K) :
    (joinedInitialColumns i j M N).rank = Module.finrank K
      ↥((stdSpan K n i.val).map (Matrix.toLin' M) ⊔
        (stdSpan K n j.val).map (Matrix.toLin' N)) := by
  rw [Matrix.rank_eq_finrank_span_cols]
  have hrange : Set.range (joinedInitialColumns i j M N).col =
      Set.range (fun a : Fin i.val => M.col (Fin.castLE (Nat.le_of_lt_succ i.isLt) a)) ∪
      Set.range (fun b : Fin j.val => N.col (Fin.castLE (Nat.le_of_lt_succ j.isLt) b)) := by
    ext v
    constructor
    · rintro ⟨a | b, rfl⟩
      · exact Or.inl ⟨a, rfl⟩
      · exact Or.inr ⟨b, rfl⟩
    · rintro (⟨a, rfl⟩ | ⟨b, rfl⟩)
      · exact ⟨Sum.inl a, rfl⟩
      · exact ⟨Sum.inr b, rfl⟩
  rw [hrange, Submodule.span_union, span_initialColumns, span_initialColumns]

/-- Joined initial columns of unitary frames compute the sum of the flag steps. -/
theorem joinedInitialColumns_rank_unitary {n : ℕ} (i j : Fin (n + 1))
    (U V : Matrix.unitaryGroup (Fin n) ℂ) :
    (joinedInitialColumns i j (U : Matrix (Fin n) (Fin n) ℂ)
      (V : Matrix (Fin n) (Fin n) ℂ)).rank =
        Module.finrank ℂ ↥((unitaryFlag U).step i ⊔ (unitaryFlag V).step j) := by
  rw [joinedInitialColumns_rank, ← unitaryFlag_stepNat, ← unitaryFlag_stepNat,
    CompleteFlag.stepNat_fin, CompleteFlag.stepNat_fin]

/-- The sum of two fixed flag steps having dimension at most `k` is a closed condition. -/
theorem isClosed_setOf_flag_sup_finrank_le {n : ℕ} (i j : Fin (n + 1)) (k : ℕ) :
    IsClosed {FG : CompleteFlag ℂ n × CompleteFlag ℂ n |
      Module.finrank ℂ ↥(FG.1.step i ⊔ FG.2.step j) ≤ k} := by
  have hq := (isOpenQuotientMap_unitaryFlag n).prodMap (isOpenQuotientMap_unitaryFlag n)
  apply hq.isQuotientMap.isCoinducing.isClosed_preimage.mp
  change IsClosed {UV : Matrix.unitaryGroup (Fin n) ℂ × Matrix.unitaryGroup (Fin n) ℂ |
    Module.finrank ℂ ↥((unitaryFlag UV.1).step i ⊔ (unitaryFlag UV.2).step j) ≤ k}
  have hmatrix : Continuous (fun UV : Matrix.unitaryGroup (Fin n) ℂ ×
      Matrix.unitaryGroup (Fin n) ℂ => joinedInitialColumns i j
        (UV.1 : Matrix (Fin n) (Fin n) ℂ) (UV.2 : Matrix (Fin n) (Fin n) ℂ)) := by
    apply continuous_matrix
    intro r c
    cases c with
    | inl a => exact (continuous_subtype_val.comp continuous_fst).matrix_elem r _
    | inr b => exact (continuous_subtype_val.comp continuous_snd).matrix_elem r _
  have hc := (Matrix.isClosed_setOf_rank_le (𝕜 := ℂ) (m := Fin n)
    (n := Fin i.val ⊕ Fin j.val) k).preimage hmatrix
  simpa only [Set.preimage_ofPred_eq, joinedInitialColumns_rank_unitary] using hc

/-- The intersection of two flag steps having dimension at least `k` is a closed condition. -/
theorem isClosed_setOf_flag_inf_finrank_ge {n : ℕ} (i j : Fin (n + 1)) (k : ℕ) :
    IsClosed {FG : CompleteFlag ℂ n × CompleteFlag ℂ n |
      k ≤ Module.finrank ℂ ↥(FG.1.step i ⊓ FG.2.step j)} := by
  by_cases hk : k ≤ i.val + j.val
  · have heq : {FG : CompleteFlag ℂ n × CompleteFlag ℂ n |
        k ≤ Module.finrank ℂ ↥(FG.1.step i ⊓ FG.2.step j)} =
        {FG : CompleteFlag ℂ n × CompleteFlag ℂ n |
          Module.finrank ℂ ↥(FG.1.step i ⊔ FG.2.step j) ≤ i.val + j.val - k} := by
      ext FG
      have hdim := (FG.1.step i).finrank_sup_add_finrank_inf_eq (FG.2.step j)
      rw [Foundations.FieldFlags.step_finrank, Foundations.FieldFlags.step_finrank] at hdim
      simp only [Set.mem_ofPred_eq]
      omega
    rw [heq]
    exact isClosed_setOf_flag_sup_finrank_le i j _
  · have heq : {FG : CompleteFlag ℂ n × CompleteFlag ℂ n |
        k ≤ Module.finrank ℂ ↥(FG.1.step i ⊓ FG.2.step j)} = ∅ := by
      ext FG
      have hdim := (FG.1.step i).finrank_sup_add_finrank_inf_eq (FG.2.step j)
      rw [Foundations.FieldFlags.step_finrank, Foundations.FieldFlags.step_finrank] at hdim
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      omega
    rw [heq]
    exact isClosed_empty

end SchubertIntersections
