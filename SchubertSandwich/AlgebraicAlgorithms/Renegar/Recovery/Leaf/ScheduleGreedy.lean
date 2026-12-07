import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Leaf.Core
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Sparse.TernaryQueries
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # The leaf's low powers are exactly the lexicographic retained rows -/

namespace PolynomialSystems

open Matrix Submodule
open scoped BigOperators

private theorem recoveryLeafWeight (u : Fin 1 → Fin 3) :
    ternaryQueryWeight (fun j => (u j).val) = (u 0).val := by
  simp [ternaryQueryWeight]

/-- The leaf enumerates its lexicographic basis in consecutive power order. -/
theorem recoveryLeafTable_greedy {X : Type*} (s : X → SignType) (u : Fin 1 → Fin 3) :
    ternaryGreedyKeeps (recoveryLeafTable s).pattern u ↔ (u 0).val < (recoveryLeafTable
      s).size := by
  let T := recoveryLeafTable s
  let A := ternaryQueryMatrix T.query T.pattern
  let row := fun (v : Fin 1 → Fin 3) (j : Fin T.size) => ternaryCharacter v (T.pattern j)
  let earlier := row '' {v | (v 0).val < (u 0).val}
  have hQuery (j : Fin T.size) : ((T.query j) 0).val = j.val := by
    exact congrArg Fin.val (congrFun (recoveryLeafTable_query s j) 0)
  have hRow (v : Fin 1 → Fin 3) (j : Fin T.size) (h : j.val = (v 0).val) : A.row j = row v := by
    have he : T.query j = v := by
      funext k
      have hk : k = 0 := Subsingleton.elim _ _
      subst k
      apply Fin.ext
      rw [hQuery, h]
    funext k
    change ternaryCharacter (T.query j) (T.pattern k) = ternaryCharacter v (T.pattern k)
    rw [he]
  have hLinear : LinearIndependent ℚ A.row := Matrix.linearIndependent_rows_iff_isUnit.mpr
    T.query_unit
  unfold ternaryGreedyKeeps
  change row u ∉ span ℚ (row '' {v | ternaryQueryWeight (fun k => (v k).val) <
    ternaryQueryWeight (fun k => (u k).val)}) ↔ (u 0).val < T.size
  simp only [recoveryLeafWeight]
  change row u ∉ span ℚ earlier ↔ (u 0).val < T.size
  constructor
  · intro hKeep
    by_contra h
    have hFull : span ℚ (Set.range A.row) = ⊤ :=
      hLinear.span_eq_top_of_card_eq_finrank' (Module.finrank_pi ℚ).symm
    have hRows : Set.range A.row ⊆ earlier := by
      rintro _ ⟨j, rfl⟩
      refine ⟨T.query j, ?_, (hRow (T.query j) j (hQuery j).symm).symm⟩
      change ((T.query j) 0).val < (u 0).val
      rw [hQuery]
      exact j.isLt.trans_le (Nat.le_of_not_gt h)
    apply hKeep
    apply span_mono hRows
    rw [hFull]
    exact Submodule.mem_top
  · intro h hMem
    let i : Fin T.size := ⟨(u 0).val, h⟩
    have hRows : earlier ⊆ A.row '' (Set.univ \ {i}) := by
      rintro _ ⟨v, hv, rfl⟩
      have hlt : (v 0).val < (u 0).val := hv
      let j : Fin T.size := ⟨(v 0).val, hlt.trans h⟩
      have hNe : j ≠ i := fun he => hlt.ne (congrArg (fun a : Fin T.size => a.val) he)
      exact ⟨j, ⟨Set.mem_univ _, fun hm => hNe (Set.mem_singleton_iff.mp hm)⟩, hRow v j rfl⟩
    have hm := span_mono hRows hMem
    rw [← hRow u i rfl] at hm
    exact (linearIndependent_iff_notMem_span.mp hLinear i) hm

end PolynomialSystems
