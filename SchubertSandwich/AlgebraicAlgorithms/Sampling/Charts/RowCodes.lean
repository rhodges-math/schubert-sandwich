import SchubertSandwich.PolynomialSystems.Elimination.SamplingOrdinals
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Readout.OrdinalProductRead
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.ActiveGradientRows

/-! # Row codes of the projected sampling family -/

namespace PolynomialSystems

/-- The row's diagonal moment coordinate is its ordinal address plus one. -/
theorem samplingRowOrdinal_add_one {m : ℕ} (a : Option (LiftedSignTest (Fin m))) :
    ((samplingRowOrdinal m).index a).val + 1 = samplingRowValue a := by
  rcases a with _ | ⟨_ | ⟨j, i⟩, b⟩
  · rfl
  · cases b <;> rfl
  · let A := FiniteOrdinal.option ((FiniteOrdinal.fin 3).prod (FiniteOrdinal.fin m))
    change ((A.prod FiniteOrdinal.bit).index (some (j, i), b)).val + 1 + 1 = _
    rw [FiniteOrdinal.prod_index_val]
    change (((FiniteOrdinal.fin 3).prod (FiniteOrdinal.fin m)).index (j, i)).val.succ * 2 +
      b.toNat + 1 + 1 = _
    rw [FiniteOrdinal.prod_index_val]
    change (j.val * m + i.val + 1) * 2 + b.toNat + 1 + 1 =
      4 + 2 * (j.val * m + i.val) + b.toNat
    ring

/-- The row tuple uses zero for the absent entry. -/
def samplingRowCode {m n d : ℕ} (s : SamplingShape m n d) (i : Fin (n + 1)) : ℕ :=
  ((samplingRowOrdinal m).index (s.rows i)).val

private theorem samplingRowCode_pos {m n d : ℕ} (s : SamplingShape m n d) (i : Fin (n + 1)) :
    0 < samplingRowCode s i ↔ ∃ a, s.rows i = some a := by
  unfold samplingRowCode
  cases he : s.rows i with
  | none =>
    change 0 < (0 : ℕ) ↔ ∃ a : LiftedSignTest (Fin m), (none : Option _) = some a
    simp
  | some a =>
    have h : 0 < ((samplingRowOrdinal m).index (some a)).val := Nat.succ_pos _
    constructor
    · intro _
      exact ⟨a, rfl⟩
    · intro _
      exact h

private theorem samplingRowCode_eq_iff {m n d : ℕ} (s : SamplingShape m n d)
    (i j : Fin (n + 1)) : samplingRowCode s i = samplingRowCode s j ↔ s.rows i = s.rows j :=
  ⟨fun h => (samplingRowOrdinal m).index.injective (Fin.ext h), congrArg (fun x =>
    ((samplingRowOrdinal m).index x).val)⟩

/-- Active-row masks can be formed by comparing the integer row codes. -/
theorem firstActiveRow_iff_code {m n d : ℕ} (s : SamplingShape m n d) (i : Fin (n + 1)) :
    firstActiveRow s.rows i ↔ 0 < samplingRowCode s i ∧
      ∀ j < i, samplingRowCode s j ≠ samplingRowCode s i := by
  unfold firstActiveRow
  constructor
  · rintro ⟨h, H⟩
    exact ⟨(samplingRowCode_pos s i).mpr h, fun j hj he => H j hj ((samplingRowCode_eq_iff
      s j i).mp he)⟩
  · rintro ⟨h, H⟩
    exact ⟨(samplingRowCode_pos s i).mp h, fun j hj he => H j hj ((samplingRowCode_eq_iff s
      j i).mpr he)⟩

end PolynomialSystems
