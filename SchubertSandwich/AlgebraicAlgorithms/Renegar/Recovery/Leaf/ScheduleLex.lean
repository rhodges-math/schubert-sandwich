import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Leaf.ScheduleGreedy
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Construction.Lex

/-! # The one-test table meets the balanced merge's lexicographic invariant -/

namespace PolynomialSystems

open scoped BigOperators

/-- The singleton sign table retains the lexicographically greedy independent leaf queries. -/
theorem recoveryLeafTable_lex {X : Type*} (s : X → SignType) :
    RecoveryLexTable (recoveryLeafTable s) := by
  let T := recoveryLeafTable s
  let E := (FiniteOrdinal.tuple (FiniteOrdinal.fin 3) 1).index
  have hAddress (j : Fin T.size) : (E (T.query j)).val = j.val := by
    change ((FiniteOrdinal.tuple (FiniteOrdinal.fin 3) 1).index (T.query j)).val = j.val
    rw [ternaryQueryOrdinal_val]
    simp only [ternaryQueryWeight, Fintype.sum_unique, Nat.sub_self, Nat.zero_sub, pow_zero,
      Nat.mul_one]
    exact congrArg Fin.val (congrFun (recoveryLeafTable_query s j) 0)
  refine ⟨?_, ?_⟩
  · intro i j hij
    change (E (T.query i)).val < (E (T.query j)).val
    rw [hAddress, hAddress]
    exact hij
  · intro i
    let e := E.symm i
    have hIndex : E e = i := E.apply_symm_apply i
    have hPower : (e 0).val = i.val := by
      have he := congrArg Fin.val hIndex
      change ((FiniteOrdinal.tuple (FiniteOrdinal.fin 3) 1).index e).val = i.val at he
      rw [ternaryQueryOrdinal_val] at he
      have hDefault : (default : Fin 1) = 0 := Subsingleton.elim _ _
      simpa only [ternaryQueryWeight, Fintype.sum_unique, Nat.sub_self, Nat.zero_sub, pow_zero,
        Nat.mul_one,
        hDefault] using he
    change retainQueryRow (fullLexTernaryQueryMatrix T.pattern) i ↔ ∃ j, E (T.query j) = i
    rw [← hIndex, fullLexTernaryQueryMatrix_retain_iff, recoveryLeafTable_greedy, hPower, hIndex]
    constructor
    · intro h
      exact ⟨⟨i.val, h⟩, Fin.ext (hAddress _)⟩
    · rintro ⟨j, h⟩
      rw [← congrArg Fin.val h, hAddress]
      exact j.isLt

end PolynomialSystems
