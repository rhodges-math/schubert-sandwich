import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Sparse.TernaryAppend
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.Stable.Subsystem

/-! # The ordered child-basis tensor agrees with the full row decisions -/

namespace PolynomialSystems

open Submodule

variable {m n l r u v c : ℕ}

/-- Stable compaction enumerates the retained rows in increasing source order. -/
theorem stableQueryRows_val_strictMono (A : Matrix (Fin m) (Fin n) ℚ) :
    StrictMono (Subtype.val ∘ stableQueryRowsEquiv A) := by
  have h : (List.ofFn (id : Fin m → Fin m)).Pairwise (· < ·) :=
    List.pairwise_ofFn.mpr fun _ _ hab => hab
  have hs : (stableIndices (stableQueryRowFlags A)).Pairwise (· < ·) :=
    h.filter _
  intro i j hij
  change (stableIndices (stableQueryRowFlags A)).get i <
    (stableIndices (stableQueryRowFlags A)).get j
  exact hs.rel_get_of_lt hij

private theorem tensorQueryEarlier_map_iff {f : Fin u → Fin m} {g : Fin v → Fin n}
    (hf : StrictMono f) (hg : StrictMono g) (a b : Fin u × Fin v) :
    tensorQueryEarlier (f a.1, g a.2) (f b.1, g b.2) ↔ tensorQueryEarlier a b := by
  constructor
  · rintro (h | ⟨he, h⟩)
    · exact Or.inl (hf.lt_iff_lt.mp h)
    · exact Or.inr ⟨hf.injective he, hg.lt_iff_lt.mp h⟩
  · rintro (h | ⟨he, h⟩)
    · exact Or.inl (hf h)
    · exact Or.inr ⟨congrArg f he, hg h⟩

private theorem tensorQueryEarlier_iff_index_lt (a b : Fin u × Fin v) :
    tensorQueryEarlier a b ↔
      (finProdFinEquiv a).val < (finProdFinEquiv b).val := by
  rw [tensorQueryEarlier_iff_radix_lt]
  change a.1.val * v + a.2.val < b.1.val * v + b.2.val ↔
    a.2.val + v * a.1.val < b.2.val + v * b.1.val
  simp only [Nat.add_comm, Nat.mul_comm]

/-- The evaluated matrix of the ordered tensor of two selected bases. -/
def retainedTensorQueryMatrix (A : Matrix (Fin m) (Fin l) ℚ)
    (B : Matrix (Fin n) (Fin r) ℚ) (left : Fin c → Fin l) (right : Fin c → Fin r)
    (f : Fin u → Fin m) (g : Fin v → Fin n) : Matrix (Fin (u * v)) (Fin c) ℚ :=
  Matrix.of fun k =>
    let s := (finProdFinEquiv : Fin u × Fin v ≃ Fin (u * v)).symm k
    tensorQueryEvaluations A B left right (f s.1, g s.2)

/-- Rebuilding the tensor in increasing retained-row order preserves the full prefix test. -/
theorem retainedTensorQueryMatrix_retain_iff (A : Matrix (Fin m) (Fin l) ℚ)
    (B : Matrix (Fin n) (Fin r) ℚ) (left : Fin c → Fin l) (right : Fin c → Fin r)
    (f : Fin u → Fin m) (g : Fin v → Fin n)
    (hf : StrictMono f) (hg : StrictMono g)
    (hf_range : ∀ i, retainQueryRow A i ↔ ∃ j, f j = i)
    (hg_range : ∀ i, retainQueryRow B i ↔ ∃ j, g j = i) (a : Fin u × Fin v) :
    retainQueryRow (retainedTensorQueryMatrix A B left right f g) (finProdFinEquiv a) ↔
      tensorQueryEvaluations A B left right (f a.1, g a.2) ∉
        span ℚ (tensorQueryEvaluations A B left right ''
          {s | tensorQueryEarlier s (f a.1, g a.2)}) := by
  let E : Fin u × Fin v ≃ Fin (u * v) := finProdFinEquiv
  let C := retainedTensorQueryMatrix A B left right f g
  let R := tensorQueryEvaluations A B left right
  let lift (s : Fin u × Fin v) : Fin m × Fin n := (f s.1, g s.2)
  have hRow (s : Fin u × Fin v) : C.row (E s) = R (lift s) := by
    change R (lift (E.symm (E s))) = _
    rw [E.symm_apply_apply]
  have hPrefix : C.row '' {k | k.val < (E a).val} =
      R '' {s | tensorQueryEarlier s (lift a) ∧ retainQueryRow A s.1 ∧ retainQueryRow B s.2} := by
    ext x
    constructor
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨s, rfl⟩ := E.surjective k
      change (E s).val < (E a).val at hk
      have hlt := (tensorQueryEarlier_iff_index_lt s a).mpr hk
      have h := (tensorQueryEarlier_map_iff hf hg s a).mpr hlt
      exact ⟨lift s, ⟨h, (hf_range _).mpr ⟨s.1, rfl⟩, (hg_range _).mpr ⟨s.2, rfl⟩⟩, (hRow s).symm⟩
    · rintro ⟨s, ⟨hs, hL, hR⟩, rfl⟩
      obtain ⟨i, hi⟩ := (hf_range _).mp hL
      obtain ⟨j, hj⟩ := (hg_range _).mp hR
      have he : lift (i, j) = s := Prod.ext hi hj
      refine ⟨E (i, j), ?_, (hRow (i, j)).trans (congrArg R he)⟩
      change (E (i, j)).val < (E a).val
      apply (tensorQueryEarlier_iff_index_lt (i, j) a).mp
      apply (tensorQueryEarlier_map_iff hf hg (i, j) a).mp
      change tensorQueryEarlier (lift (i, j)) (lift a)
      rwa [he]
  refine (retainQueryRow_iff_not_mem_earlier C (E a)).trans ?_
  rw [hRow, hPrefix, tensorQuery_earlier_span_eq_retained A B left right (lift a)]

end PolynomialSystems
