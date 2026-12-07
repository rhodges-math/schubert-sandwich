import SchubertSandwich.SchubertIntersections.CellDecomposition
import SchubertSandwich.SchubertIntersections.ForMathlib.CoordinateSpans
import SchubertSandwich.FlagVarieties.Schubert.Preimage
import Mathlib.Data.Fintype.Fin

/-!
# Relative ranks of permutation and cell flags

The sum of an initial permutation span with the first coordinate span has
dimension equal to the coordinate cutoff plus the southwest Bruhat rank.
Upper-triangular transport preserves the reference coordinate flag.

## Main results

* `permRingFlag_sum_finrank` computes the relative dimension from the Bruhat rank matrix.
-/

noncomputable section

namespace SchubertIntersections

open FlagVarieties FlagVarieties.Foundations Schubert

universe u

/-- A permutation flag step is the coordinate span on the corresponding prefix of its values. -/
theorem permRingFlag_step_spanSubset {K : Type u} [Field K] {n : ℕ}
    (w : Equiv.Perm (Fin n)) (p : Fin n) :
    ((permRingFlag n w K).step p.succ).toSubmodule =
      Pi.spanSubset K (w '' {i : Fin n | i ≤ p}) := by
  rw [permRingFlag_step]
  have hprefix : {i : Fin n | i.val < p.succ.val} = {i : Fin n | i ≤ p} := by
    ext i
    simp only [Fin.val_succ, Nat.lt_succ_iff, Fin.le_def]
  simp only [Pi.spanSubset, Set.image_image, hprefix, Pi.basisFun_apply]

/-- The cardinality of the coordinate union is the cutoff plus the southwest rank number. -/
theorem card_permutation_prefix_union {n : ℕ} (w : Equiv.Perm (Fin n)) (p q : Fin n) :
    (w '' {i : Fin n | i ≤ p} ∪ {r : Fin n | r.val < q.val}).ncard =
      q.val + FinPermutation.bruhatRank w p q := by
  let S := (Finset.univ.filter fun i : Fin n => i ≤ p).image w
  let T := Finset.univ.filter fun r : Fin n => r.val < q.val
  have hS : (S : Set (Fin n)) = w '' {i : Fin n | i ≤ p} := by
    ext r
    simp [S]
  have hT : (T : Set (Fin n)) = {r : Fin n | r.val < q.val} := by
    ext r
    simp [T]
  have hdiff : S \ T =
      (Finset.univ.filter fun i : Fin n => i ≤ p ∧ q.val ≤ (w i).val).image w := by
    ext r
    simp only [S, T, Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, not_lt]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, hr⟩
      exact ⟨i, ⟨hi, hr⟩, rfl⟩
    · rintro ⟨i, ⟨hi, hr⟩, rfl⟩
      exact ⟨⟨i, hi, rfl⟩, hr⟩
  have hTcard : T.card = q.val := by
    simpa only [T, Nat.min_eq_right (Nat.le_of_lt q.isLt)] using
      (Fin.card_filter_val_lt (n := n) (m := q.val))
  rw [← hS, ← hT, ← Finset.coe_union, Set.ncard_coe_finset]
  have hc := Finset.card_sdiff_add_card S T
  rw [hdiff, Finset.card_image_of_injective _ w.injective, hTcard] at hc
  simpa only [FinPermutation.bruhatRank, Fin.le_def, Nat.add_comm] using hc.symm

/-- The relative sum dimension of a permutation flag is the cutoff plus its Bruhat rank. -/
theorem permRingFlag_sum_finrank {K : Type u} [Field K] {n : ℕ}
    (w : Equiv.Perm (Fin n)) (p q : Fin n) :
    Module.finrank K ↥(((permRingFlag n w K).step p.succ).toSubmodule ⊔
      stdSpan K n q.val) = q.val + FinPermutation.bruhatRank w p q := by
  rw [permRingFlag_step_spanSubset]
  change Module.finrank K ↥(Pi.spanSubset K (w '' {i : Fin n | i ≤ p}) ⊔
    Pi.spanSubset K {r : Fin n | r.val < q.val}) = _
  rw [← Pi.spanSubset_union, Pi.dim_spanSubset]
  exact card_permutation_prefix_union w p q

/-- Upper-triangular transport preserves the relative dimensions with the reference flag. -/
theorem matrixFlag_upper_sum_finrank {K : Type u} [Field K] {n : ℕ}
    (w : Equiv.Perm (Fin n)) {b : Matrix (Fin n) (Fin n) K}
    (hb : b.IsUpperTriangular) (hbdet : IsUnit b.det)
    {hgb : IsUnit (b * (w.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) K)).det}
    (p q : Fin n) :
    Module.finrank K ↥(((matrixFlag
      (b * (w.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) K)) hgb).step p.succ).toSubmodule ⊔
        stdSpan K n q.val) = q.val + FinPermutation.bruhatRank w p q := by
  let : Invertible b := b.invertibleOfIsUnitDet hbdet
  let e := b.toLinearEquiv' (b.invertibleOfIsUnitDet hbdet)
  have hPw : IsUnit (w.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) K).det := by
    rw [Matrix.det_permutation]
    exact (Equiv.Perm.sign w.symm).isUnit.map (Int.castRingHom K)
  have hE : (stdSpan K n q.val).map (Matrix.toLin' b) = stdSpan K n q.val :=
    (map_stdSpan_eq_iff b).mpr hb q.val
  let S := (stdSpan K n p.succ.val).map
    (Matrix.toLin' (w.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) K))
  have hbase : Module.finrank K ↥(S ⊔ stdSpan K n q.val) =
      q.val + FinPermutation.bruhatRank w p q := by
    rw [show S = ((matrixFlag
      (w.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) K) hPw).step p.succ).toSubmodule from
        (matrixFlag_step _ _ _).symm]
    change Module.finrank K ↥(((matrixFlag (permMatrix (A := K) n w) hPw).step
      p.succ).toSubmodule ⊔ stdSpan K n q.val) = _
    rw [← permRingFlag_eq_matrixFlag w K]
    exact permRingFlag_sum_finrank w p q
  rw [matrixFlag_step, Matrix.toLin'_mul, Submodule.map_comp]
  change Module.finrank K ↥(S.map (Matrix.toLin' b) ⊔ stdSpan K n q.val) = _
  calc
    _ = Module.finrank K ↥((S ⊔ stdSpan K n q.val).map e.toLinearMap) := by
      rw [Submodule.map_sup, Matrix.toLinearEquiv'_apply, hE]
    _ = _ := (e.finrank_map_eq _).trans hbase

/-- Every affine cell flag has the relative rank matrix of its permutation. -/
theorem cellFlag_sum_finrank {K : Type u} [Field K] {n : ℕ}
    (w : Equiv.Perm (Fin n)) (x : CellIndex w → K) (p q : Fin n) :
    Module.finrank K ↥(((cellFlag w x).step p.succ).toSubmodule ⊔ stdSpan K n q.val) =
      q.val + FinPermutation.bruhatRank w p q := by
  obtain ⟨b, hbdet, hb, hgb, hflag⟩ := cellFlag_eq_upper_perm w x
  rw [hflag]
  exact matrixFlag_upper_sum_finrank w hb hbdet p q

/-- Distinct permutation cells have no flags in common. -/
theorem eq_of_cellFlag_eq {K : Type u} [Field K] {n : ℕ}
    {w v : Equiv.Perm (Fin n)} {x : CellIndex w → K} {y : CellIndex v → K}
    (h : cellFlag w x = cellFlag v y) : w = v := by
  have hrank : ∀ p q, FinPermutation.bruhatRank w p q = FinPermutation.bruhatRank v p q := by
    intro p q
    have heq := congrArg (fun P : CoordinateFlag K n =>
      Module.finrank K ↥((P.step p.succ).toSubmodule ⊔ stdSpan K n q.val)) h
    rw [cellFlag_sum_finrank, cellFlag_sum_finrank] at heq
    exact Nat.add_left_cancel heq
  exact FinPermutation.strongBruhat_antisymm (fun p q => (hrank p q).le)
    (fun p q => (hrank p q).symm.le)

end SchubertIntersections
