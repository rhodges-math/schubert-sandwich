import SchubertSandwich.PolynomialSystems.Roadmaps.GoodRank

/-! # Uniform positive weights for a good-rank leading matrix -/

namespace PolynomialSystems

open Matrix

variable {K α β : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype α] [Fintype β]

/-- A positive Cauchy matrix can always be chosen with every entry at most one. -/
theorem exists_goodRank_positive_le_one :
    ∃ B : Matrix α β K, HasGoodRank B ∧ ∀ i j, 0 < B i j ∧ B i j ≤ 1 := by
  let a (i : α) := ((Fintype.equivFin α i).val : K) + 1
  let b (j : β) := ((Fintype.equivFin β j).val : K) + 1
  have ha : Function.Injective a := by
    intro i j h
    apply (Fintype.equivFin α).injective
    apply Fin.ext
    have h' := add_right_cancel h
    exact_mod_cast h'
  have hb : Function.Injective b := by
    intro i j h
    apply (Fintype.equivFin β).injective
    apply Fin.ext
    have h' := add_right_cancel h
    exact_mod_cast h'
  have hab (i : α) (j : β) : 1 ≤ a i + b j := by
    dsimp only [a, b]
    linarith [Nat.cast_nonneg (α := K) (Fintype.equivFin α i).val,
      Nat.cast_nonneg (α := K) (Fintype.equivFin β j).val]
  have hp (i : α) (j : β) : 0 < a i + b j := one_pos.trans_le (hab i j)
  exact ⟨Matrix.of (fun i j => (a i + b j)⁻¹),
    hasGoodRank_cauchy a b ha hb (fun i j => (hp i j).ne'),
    fun i j => ⟨inv_pos.mpr (hp i j), inv_le_one_of_one_le₀ (hab i j)⟩⟩

end PolynomialSystems
