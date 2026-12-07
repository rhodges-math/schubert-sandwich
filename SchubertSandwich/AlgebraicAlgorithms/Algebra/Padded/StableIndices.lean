import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.Stable.SignTable

/-! # The circuit's padded gather supplies indices in the logical slot range -/

namespace PolynomialSystems

/-- Configured slots retain their flag. The remainder of the frame has false flags. -/
def paddedIndexFlags {m capacity : ℕ} (p : Fin m → Bool) (i : Fin capacity) : Bool :=
  if h : i.val < m then p ⟨i.val, h⟩ else false

/-- The padded flag agrees with the original flag at an original index. -/
theorem paddedIndexFlags_castLE {m capacity : ℕ} (h : m ≤ capacity) (p : Fin m → Bool)
    (i : Fin m) : paddedIndexFlags p (i.castLE h) = p i := by
  exact dite_eq_left i.isLt

private theorem paddedIndexFlags_lt {m capacity : ℕ} (p : Fin m → Bool)
    (i : Fin capacity) (h : paddedIndexFlags p i = true) : i.val < m := by
  by_contra hn
  rw [paddedIndexFlags, dite_eq_right hn] at h
  contradiction

/-- Padding with false flags preserves the entire stable index list, in order. -/
theorem stableIndices_paddedMap {m capacity : ℕ} (h : m ≤ capacity) (p : Fin m → Bool) :
    stableIndices (paddedIndexFlags (capacity := capacity) p) =
      (stableIndices p).map (Fin.castLE h) := by
  let source := List.ofFn (id : Fin capacity → Fin capacity)
  have hTake : source.take m = List.ofFn (Fin.castLE h) := by
    apply List.ext_getElem (by
      simp only [source, List.length_take, List.length_ofFn, Nat.min_eq_left h])
    intro i hi hj
    rw [List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
    exact Fin.ext rfl
  have hDrop : (source.drop m).filter (paddedIndexFlags p) = [] := by
    rw [List.filter_eq_nil_iff]
    intro i hi hPass
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
    have hn : ¬ ((source.drop m)[j]).val < m := by
      rw [List.getElem_drop, List.getElem_ofFn]
      change ¬ m + j < m
      omega
    exact hn (paddedIndexFlags_lt p _ hPass)
  have hMap : List.ofFn (Fin.castLE h) = (List.ofFn id).map (Fin.castLE h) := by
    rw [List.map_ofFn]
    rfl
  change source.filter (paddedIndexFlags p) = _
  rw [← List.take_append_drop m source, List.filter_append, hTake, hDrop, List.append_nil, hMap,
    List.filter_map]
  have he : paddedIndexFlags p ∘ Fin.castLE h = p :=
    funext (paddedIndexFlags_castLE h p)
  simp only [he, stableIndices]

/-- Read a payload by logical rank through the same padded physical address. -/
theorem stableIndices_paddedRead {α : Type*} {m capacity : ℕ} (h : m ≤ capacity) (p : Fin m → Bool)
    (read : Fin capacity → α) (slot : ℕ) :
    (((stableIndices (paddedIndexFlags (capacity := capacity) p))[slot]?).map read) =
      (((stableIndices p)[slot]?).map (read ∘ Fin.castLE h)) := by
  rw [stableIndices_paddedMap h, List.getElem?_map, Option.map_map]

end PolynomialSystems
