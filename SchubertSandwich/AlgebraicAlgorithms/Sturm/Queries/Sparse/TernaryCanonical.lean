import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Sparse.TernaryAddress

/-! # Canonical sparse words are determined by their occupied literals -/

namespace PolynomialSystems

/-- Active slots have increasing coordinates, and padding follows all active slots. -/
def sparseTernarySlotBefore {m : ℕ} : TernaryQuerySlot m → TernaryQuerySlot m → Prop
  | _, none => True
  | some a, some b => a.1 < b.1
  | none, some _ => False

/-- The exact canonical record accepted by the sparse query bank. -/
def SparseTernaryCanonical {m count : ℕ} (w : Fin count → TernaryQuerySlot m) : Prop :=
  (List.ofFn w).Pairwise sparseTernarySlotBefore

/-- A padded query is canonical exactly when each earlier slot precedes each later slot in the slot
order. -/
theorem sparseTernaryCanonical_iff_slots {m count : ℕ} (w : Fin count → TernaryQuerySlot m) :
    SparseTernaryCanonical w ↔ ∀ i j, i < j → sparseTernarySlotBefore (w i) (w j) :=
  List.pairwise_ofFn

/-- Encoding a supported exponent vector yields a canonical padded query. -/
theorem sparseTernaryCanonical_encode {m count : ℕ} (e : Fin m → Fin 3)
    (h : (ternaryQuerySupport e).card ≤ count) : SparseTernaryCanonical (sparseTernaryQueryEncode
      e h) := by
  unfold SparseTernaryCanonical
  rw [ofFn_sparseTernaryQueryEncode, sparseTernaryPadded, List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · exact List.pairwise_map.mpr (List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort _))
  · simp [sparseTernarySlotBefore]
  · intro a _ b hb
    have hnone := (List.mem_replicate.mp hb).2
    subst b
    cases a <;> trivial

private theorem sparseSlotList_normalForm {m : ℕ} (l : List (TernaryQuerySlot m))
    (hl : l.Pairwise sparseTernarySlotBefore) :
    l = (l.filterMap id).map some ++ List.replicate (l.length - (l.filterMap id).length) none := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨hfirst, htail⟩ := List.pairwise_cons.mp hl
    cases hd with
    | none =>
      have he : tl = List.replicate tl.length none := List.eq_replicate_of_mem (by
        intro s hs
        cases s with
        | none => rfl
        | some _ => exact False.elim (hfirst _ hs))
      have hf : tl.filterMap id = [] := by rw [he]; simp
      change none :: tl = (tl.filterMap id).map some ++
        List.replicate (tl.length + 1 - (tl.filterMap id).length) none
      rw [hf]
      simpa only [List.map_nil, List.nil_append, List.length_nil, Nat.sub_zero, List.replicate_succ]
        using congrArg (List.cons none) he
    | some p =>
      simp only [List.filterMap_cons, id_eq, List.map_cons, List.length_cons,
        Nat.succ_sub_succ_eq_sub, List.cons_append]
      exact congrArg (List.cons (some p)) (ih htail)

private theorem sparseSlotList_entries_ordered {m : ℕ} (l : List (TernaryQuerySlot m))
    (hl : l.Pairwise sparseTernarySlotBefore) :
    (l.filterMap id).Pairwise (fun a b => a.1 < b.1) := by
  apply List.Pairwise.filterMap id _ hl
  intro a b hab c hc d hd
  change a = some c at hc
  change b = some d at hd
  subst a
  subst b
  exact hab

/-- Fixed-width canonical words are recovered from the two flag membership tests. -/
theorem sparseTernaryCanonical_eq_of_mem {m count : ℕ} {u v : Fin count → TernaryQuerySlot m}
    (hu : SparseTernaryCanonical u) (hv : SparseTernaryCanonical v)
    (hm : ∀ i flag, some (i, flag) ∈ List.ofFn u ↔ some (i, flag) ∈ List.ofFn v) : u = v := by
  let a := List.ofFn u
  let b := List.ofFn v
  have ha := sparseSlotList_entries_ordered a hu
  have hb := sparseSlotList_entries_ordered b hv
  have nodup (l : List (Fin m × Bool)) (hl : l.Pairwise (fun p q => p.1 < q.1)) : l.Nodup := by
    apply hl.imp
    intro p q hlt he
    subst q
    exact (lt_irrefl _ hlt)
  have memb (l : List (TernaryQuerySlot m)) (p : Fin m × Bool) :
      p ∈ l.filterMap id ↔ some p ∈ l := by
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨s, hs, he⟩
      change s = some p at he
      rwa [← he]
    · intro hs
      exact ⟨some p, hs, rfl⟩
  have hPerm : (a.filterMap id).Perm (b.filterMap id) := by
    apply (List.perm_ext_iff_of_nodup (nodup _ ha) (nodup _ hb)).mpr
    rintro ⟨i, flag⟩
    rw [memb, memb]
    exact hm i flag
  have he := List.Perm.eq_of_pairwise (fun _ _ _ _ hlt hgt => False.elim (lt_asymm hlt hgt))
    ha hb hPerm
  apply List.ofFn_injective
  change a = b
  have hla : a.length = count := List.length_ofFn
  have hlb : b.length = count := List.length_ofFn
  calc
    a = (a.filterMap id).map some ++ List.replicate (count - (a.filterMap id).length) none := by
      rw [← hla]; exact sparseSlotList_normalForm a hu
    _ = (b.filterMap id).map some ++ List.replicate (count - (b.filterMap id).length) none
      := by rw [he]
    _ = b := by rw [← hlb]; exact (sparseSlotList_normalForm b hv).symm

/-- A canonical record with the prescribed literal bits is the exact encoder output. -/
theorem sparseTernaryCanonical_eq_encode {m count : ℕ} (e : Fin m → Fin 3)
    (h : (ternaryQuerySupport e).card ≤ count) (w : Fin count → TernaryQuerySlot m)
    (hw : SparseTernaryCanonical w)
    (hBits : ∀ i flag, some (i, flag) ∈ List.ofFn w ↔ e i ≠ 0 ∧ decide (e i = 2) = flag) :
    w = sparseTernaryQueryEncode e h := by
  apply sparseTernaryCanonical_eq_of_mem hw (sparseTernaryCanonical_encode e h)
  intro i flag
  rw [ofFn_sparseTernaryQueryEncode, sparseTernaryPadded_mem]
  exact hBits i flag

end PolynomialSystems
