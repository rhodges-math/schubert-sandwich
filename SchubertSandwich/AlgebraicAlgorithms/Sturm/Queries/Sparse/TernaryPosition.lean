import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Sparse.TernaryAddress

/-! # Prefix counts identify the occupied positions of the sparse word -/

namespace PolynomialSystems

variable {m : ℕ}

/-- The rank of an occupied coordinate in the increasing support list. -/
def ternarySupportRank (e : Fin m → Fin 3) (i : Fin m) (hi : i ∈ ternaryQuerySupport e) :
    Fin (ternaryQuerySupport e).card :=
  ((ternaryQuerySupport e).orderIsoOfFin rfl).symm ⟨i, hi⟩

/-- A prefix-rank lookup yields the occupied coordinate's exact token in the canonical word. -/
theorem sparseTernaryPadded_getElem_rank {count : ℕ} (e : Fin m → Fin 3)
    (h : (ternaryQuerySupport e).card ≤ count) (i : Fin m)
    (hi : i ∈ ternaryQuerySupport e) :
    (sparseTernaryPadded count e)[(ternarySupportRank e i hi).val]'(
      by rw [sparseTernaryPadded_length h]; exact (ternarySupportRank e i hi).isLt.trans_le h) =
      some (i, decide (e i = 2)) := by
  let S := ternaryQuerySupport e
  let j := ternarySupportRank e i hi
  have hlist : j.val < (S.sort.map fun k => some (k, decide (e k = 2))).length := by
    simpa only [List.length_map, Finset.length_sort] using j.isLt
  let active := S.sort.map fun k => some (k, decide (e k = 2))
  let padding := List.replicate (count - S.card) (none : TernaryQuerySlot m)
  have hwhole : j.val < (active ++ padding).length := by
    rw [List.length_append]
    exact hlist.trans_le (Nat.le_add_right _ _)
  change (active ++ padding)[j.val]'hwhole = _
  rw [List.getElem_append_left (show j.val < active.length from hlist)]
  change (S.sort.map fun k => some (k, decide (e k = 2)))[j.val]'hlist = _
  rw [List.getElem_map]
  have hget : (S.sort)[j.val]'(by simpa only [Finset.length_sort] using j.isLt) = i := by
    have hs : S.orderIsoOfFin rfl j = (⟨i, hi⟩ : S) :=
      (S.orderIsoOfFin rfl).apply_symm_apply _
    have he := congrArg Subtype.val hs
    change (S.sort)[j.val]'(by rw [Finset.length_sort]; exact j.isLt) = i at he
    exact he
  rw [hget]

/-- A known prefix count gives the exact nonempty encoded slot. -/
theorem sparseTernaryQueryEncode_getElem_rank {count : ℕ} (e : Fin m → Fin 3)
    (h : (ternaryQuerySupport e).card ≤ count) (i : Fin m) (hi : i ∈ ternaryQuerySupport e) :
    sparseTernaryQueryEncode e h ((ternarySupportRank e i hi).castLE h) =
      some (i, decide (e i = 2)) := by
  simpa only [sparseTernaryQueryEncode, List.get_eq_getElem, Fin.val_cast, Fin.val_castLE] using
    sparseTernaryPadded_getElem_rank e h i hi

/-- Slots at or beyond the support count contain padding. -/
theorem sparseTernaryQueryEncode_padding {count : ℕ} (e : Fin m → Fin 3)
    (h : (ternaryQuerySupport e).card ≤ count) (k : Fin count)
    (hk : (ternaryQuerySupport e).card ≤ k.val) :
    sparseTernaryQueryEncode e h k = none := by
  let active := (ternaryQuerySupport e).sort.map fun j => some (j, decide (e j = 2))
  let padding := List.replicate (count - (ternaryQuerySupport e).card) (none : TernaryQuerySlot m)
  have hwhole : k.val < (active ++ padding).length := by
    change k.val < (sparseTernaryPadded count e).length
    rw [sparseTernaryPadded_length h]
    exact k.isLt
  have hactive : active.length ≤ k.val := by
    simpa only [active, List.length_map, Finset.length_sort] using hk
  change (active ++ padding)[k.val]'hwhole = none
  rw [List.getElem_append_right hactive]
  simp [padding]

end PolynomialSystems
