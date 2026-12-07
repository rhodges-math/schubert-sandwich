import SchubertSandwich.SchubertIntersections.Coefficient

/-!
# Genuine Schubert coefficients in ranks zero and one

A complete flag in dimension at most one has only its prescribed endpoints.
Every translated Schubert intersection consequently consists of that unique
flag. The generic-intersection definition of the coefficient is therefore one.
-/

noncomputable section

namespace SchubertIntersections

open FlagVarieties FlagVarieties.Foundations Schubert Schubert.Geometry Schubert.FinPermutation

/-- In dimension at most one, the coordinate flag space has at most one element. -/
theorem coordinateFlag_subsingleton_small_rank {n : ℕ} (hn : n ≤ 1) :
    Subsingleton (CoordinateFlag ℂ n) := by
  refine ⟨fun F G => ?_⟩
  apply (fieldFlagHomeomorph n).injective
  apply CompleteFlag.ext
  intro j
  by_cases hj : j = 0
  · rw [hj, (fieldFlagHomeomorph n F).step_zero, (fieldFlagHomeomorph n G).step_zero]
  · have hjval : j.val ≠ 0 := fun h => hj (Fin.ext h)
    have hjlast : j = Fin.last n := by
      apply Fin.ext
      have hbound := j.isLt
      change j.val = n
      omega
    rw [hjlast, (fieldFlagHomeomorph n F).step_last, (fieldFlagHomeomorph n G).step_last]

/-- Every translated intersection in dimension at most one has exactly one flag. -/
theorem schubertIntersectionSet.card_small_rank {n : ℕ} (hn : n ≤ 1)
    (a b c : Equiv.Perm (Fin n))
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :
    Nat.card (schubertIntersectionSet a b c gh) = 1 := by
  have : Subsingleton (CoordinateFlag ℂ n) := coordinateFlag_subsingleton_small_rank hn
  have : Nonempty (schubertIntersectionSet a b c gh) := by
    let P := cellFlag a (fun _ => (0 : ℂ))
    refine ⟨⟨P, ?_⟩⟩
    change P ∈ schubertSet a ∧ flagTransport n (gh.1⁻¹, P) ∈ schubertSet b ∧
      flagTransport n (gh.2⁻¹, P) ∈ schubertSet c
    refine ⟨cellFlag_mem_schubertSet a _, ?_, ?_⟩
    · have hflag : flagTransport n (gh.1⁻¹, P) = cellFlag b (fun _ => (0 : ℂ)) :=
        Subsingleton.elim _ _
      rw [hflag]
      exact cellFlag_mem_schubertSet b _
    · have hflag : flagTransport n (gh.2⁻¹, P) = cellFlag c (fun _ => (0 : ℂ)) :=
        Subsingleton.elim _ _
      rw [hflag]
      exact cellFlag_mem_schubertSet c _
  exact Nat.card_unique

/-- Every genuine Schubert coefficient in rank at most one equals one. -/
theorem schubertCoefficient_of_rank_le_one {n : ℕ} (hn : n ≤ 1)
    (u v w : Equiv.Perm (Fin n)) : schubertCoefficient u v w = 1 := by
  have hlength (σ : Equiv.Perm (Fin n)) : length σ = 0 := by
    have hperm : σ = Equiv.refl (Fin n) := by
      ext i
      have hi := i.isLt
      have hσ := (σ i).isLt
      omega
    rw [hperm, length_refl]
  have hbalanced : length w = length u + length v := by
    rw [hlength w, hlength u, hlength v]
  rw [schubertCoefficient_of_balanced u v w hbalanced]
  unfold genericIntersectionCount
  exact schubertIntersectionSet.card_small_rank hn _ _ _ _

/-- The raw algorithm's genuine rank-one coefficient is one for all three permutations. -/
theorem schubertCoefficient_rank_one (u v w : Equiv.Perm (Fin 1)) :
    schubertCoefficient u v w = 1 :=
  schubertCoefficient_of_rank_le_one (by decide) u v w

/-- The unique rank-zero Schubert coefficient is one. -/
theorem schubertCoefficient_rank_zero (u v w : Equiv.Perm (Fin 0)) :
    schubertCoefficient u v w = 1 :=
  schubertCoefficient_of_rank_le_one (by decide) u v w

end SchubertIntersections
