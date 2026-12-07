import SchubertSandwich.SchubertIntersections.PluckerMinorVanishing

/-! # Southwest rank obstructions for Plücker minors

An upper triangular minor vanishes when too many of its rows lie above a fixed
threshold for its selected columns. On an initial column set these counts are
the southwest ranks defining the Bruhat order.
-/

namespace SchubertIntersections

open FlagVarieties Matrix Schubert Schubert.FinPermutation

variable {R : Type*} [CommRing R] {n r : ℕ}

/-- An upper triangular minor vanishes if its rows exceed a column threshold count. -/
theorem pluckerMinor_upper_eq_zero_of_rank_lt
    (A : Matrix (Fin n) (Fin n) R) (hA : A.IsUpperTriangular)
    (I J : Fin r → Fin n) (q : Fin n)
    (h : (Finset.univ.filter fun i => q ≤ J i).card <
      (Finset.univ.filter fun i => q ≤ I i).card) :
    (A.submatrix I J).det = 0 := by
  rw [Matrix.det_apply']
  apply Finset.sum_eq_zero
  intro σ _
  have hex : ∃ i : Fin r, J i < I (σ i) := by
    by_contra hnot
    have hle : ∀ i : Fin r, I (σ i) ≤ J i := by
      intro i
      exact le_of_not_gt (fun hlt => hnot ⟨i, hlt⟩)
    have hsubset : (Finset.univ.filter fun i => q ≤ I (σ i)) ⊆
        Finset.univ.filter fun i => q ≤ J i := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.trans (hle i)⟩
    let e : {i : Fin r // q ≤ I (σ i)} ≃ {i : Fin r // q ≤ I i} :=
      { toFun := fun i => ⟨σ i.val, i.prop⟩
        invFun := fun i => ⟨σ.symm i.val, by simpa only [σ.apply_symm_apply] using i.prop⟩
        left_inv := fun i => Subtype.ext (σ.symm_apply_apply i.val)
        right_inv := fun i => Subtype.ext (σ.apply_symm_apply i.val) }
    have hcard : (Finset.univ.filter fun i => q ≤ I (σ i)).card =
        (Finset.univ.filter fun i => q ≤ I i).card := by
      simpa only [Fintype.card_subtype] using Fintype.card_congr e
    have hs := Finset.card_le_card hsubset
    rw [hcard] at hs
    exact (not_le_of_gt h) hs
  obtain ⟨i, hi⟩ := hex
  have hz : (∏ j : Fin r, (A.submatrix I J) (σ j) j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (hA hi)
  rw [hz, mul_zero]

/-- Threshold counts among the first p+1 permutation values are the southwest ranks. -/
theorem pluckerInitial_card_above (w : Equiv.Perm (Fin n)) (p q : Fin n)
    (hp : p.val + 1 ≤ n) :
    (Finset.univ.filter fun i : Fin (p.val + 1) =>
      q ≤ w (Fin.castLEOrderEmb hp i)).card = bruhatRank w p q := by
  let J := Fin.castLEOrderEmb hp
  change (Finset.univ.filter fun i : Fin (p.val + 1) => q ≤ w (J i)).card =
    (Finset.univ.filter fun i : Fin n => i ≤ p ∧ q ≤ w i).card
  apply Finset.card_bij (fun i _ => J i)
  · intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, (Finset.mem_filter.mp hi).2⟩
    change i.val ≤ p.val
    have := i.isLt
    omega
  · intro i _ j _ hij
    exact J.injective hij
  · intro i hi
    have hp' : i.val < p.val + 1 := by
      have := (Finset.mem_filter.mp hi).2.1
      change i.val ≤ p.val at this
      omega
    let j : Fin (p.val + 1) := ⟨i.val, hp'⟩
    have hj : J j = i := Fin.ext rfl
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hj⟩
    rw [hj]
    exact (Finset.mem_filter.mp hi).2.2

end SchubertIntersections
