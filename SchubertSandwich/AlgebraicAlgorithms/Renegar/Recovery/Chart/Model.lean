import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Construction.LexMerge
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Capacity
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Leaf.ScheduleLex

/-! # Exact local sign tables of the contiguous subtrees -/

namespace PolynomialSystems

open RelativizedClasses

/-- Reading the same profile under an equal sign function preserves the compressed rows. -/
def CompressedSignTable.recoveryChangeSigns {X : Type*} {k : ℕ}
    {u v : X → Fin k → SignType} (T : CompressedSignTable u) (h : u = v) :
    CompressedSignTable v where
  size := T.size
  pattern := T.pattern
  query := T.query
  label := T.label
  label_spec x := (T.label_spec x).trans (congrFun h x)
  label_surjective := T.label_surjective
  pattern_injective := T.pattern_injective
  query_unit := T.query_unit

/-- Replacing the sign family by a pointwise equal family preserves the recovered table's
lexicographic certificate. -/
theorem RecoveryLexTable.recoveryChangeSigns {X : Type*} {k : ℕ}
    {u v : X → Fin k → SignType} {T : CompressedSignTable u} (hT : RecoveryLexTable T) (h : u = v) :
    RecoveryLexTable (T.recoveryChangeSigns h) := by
  exact ⟨hT.increasing, hT.range⟩

/-- Transporting the coordinate dimension along an equality preserves the recovered table's
lexicographic certificate. -/
theorem RecoveryLexTable.recoveryReindex_finCongr {X : Type*} {k l : ℕ}
    {u : X → Fin k → SignType} {T : CompressedSignTable u} (hT : RecoveryLexTable T) (h : l = k) :
    RecoveryLexTable (T.recoveryReindex (finCongr h)) := by
  subst l
  exact ⟨hT.increasing, hT.range⟩

variable {X : Type*} [Fintype X] {m slot : ℕ}

/-- The model contains the conserved profile set and its canonical query basis. -/
structure RecoveryChartNode (signs : X → Fin m → SignType) (k first : ℕ) where
  /-- The compressed sign table for the chart's local coordinates. -/
  table : CompressedSignTable (fun x => recoveryLocalSign (k := 2 ^ k) first (signs x))
  lex : RecoveryLexTable table

omit [Fintype X] in
/-- The one-coordinate recovery leaf carries exactly the local sign at its starting coordinate. -/
theorem recoveryChartNode_leaf_signs (signs : X → Fin m → SignType) (first : ℕ) :
    recoveryLeafSigns (fun x => recoveryLocalSign (k := 2 ^ 0) first (signs x) 0) =
      fun x => recoveryLocalSign (k := 2 ^ 0) first (signs x) := by
  funext x j
  have hj : j = 0 := Subsingleton.elim j 0
  subst j
  rfl

/-- The leaf performs one-test compression. Every higher node takes the two ordered children. -/
noncomputable def recoveryChartNode (signs : X → Fin m → SignType) (hCap : Fintype.card X ≤ slot) :
    (k first : ℕ) → RecoveryChartNode signs k first
  | 0, first =>
    let S := recoveryLeafTable (fun x => recoveryLocalSign (k := 2 ^ 0) first (signs x) 0)
    let hEq := recoveryChartNode_leaf_signs signs first
    ⟨S.recoveryChangeSigns hEq, (recoveryLeafTable_lex _).recoveryChangeSigns hEq⟩
  | k + 1, first => by
    let left := recoveryChartNode signs hCap k first
    let right := recoveryChartNode signs hCap k (first + 2 ^ k)
    let hl := left.table.size_le.trans hCap
    let hr := right.table.size_le.trans hCap
    let T := recoveryMergedTable left.table right.table hl hr
    let hLex := recoveryMergedTable_lex left.table right.table left.lex right.lex hl hr
    have hLength : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, Nat.mul_two]
    let T' := T.recoveryReindex (finCongr hLength)
    have hs : (fun x => ternaryQueryAppend (recoveryLocalSign (k := 2 ^ k) first (signs x))
        (recoveryLocalSign (k := 2 ^ k) (first + 2 ^ k) (signs x)) ∘ finCongr hLength) =
        fun x => recoveryLocalSign (k := 2 ^ (k + 1)) first (signs x) := by
      funext x
      rw [recoveryLocalSign_append]
      have hIndex (j : Fin (2 ^ (k + 1))) : ((finCongr hLength) j).val = j.val := rfl
      funext j
      unfold Function.comp recoveryLocalSign
      rw [hIndex]
    exact ⟨T'.recoveryChangeSigns hs, (hLex.recoveryReindex_finCongr hLength).recoveryChangeSigns
      hs⟩

end PolynomialSystems
