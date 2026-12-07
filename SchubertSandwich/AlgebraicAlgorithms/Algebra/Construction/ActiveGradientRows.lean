import SchubertSandwich.PolynomialSystems.Elimination.SamplingRowAddresses
import Mathlib.Data.Finset.Max

/-! # Distinct active constraints at their first row addresses -/

namespace PolynomialSystems

variable {m n : ℕ}

/-- A row contributes once precisely when it is present and has no earlier copy. -/
def firstActiveRow (rows : Fin n → Option (LiftedSignTest (Fin m))) (i : Fin n) : Prop :=
  (∃ a, rows i = some a) ∧ ∀ j < i, rows j ≠ rows i

private theorem exists_firstActiveRow (rows : Fin n → Option (LiftedSignTest (Fin m)))
    {a : LiftedSignTest (Fin m)} (ha : a ∈ addressedActiveSet rows) :
    ∃ i, firstActiveRow rows i ∧ rows i = some a := by
  classical
  obtain ⟨i, hi⟩ := (mem_addressedActiveSet_iff rows a).mp ha
  let S := Finset.univ.filter (fun j => rows j = some a)
  have hS : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let k := S.min' hS
  have hk : rows k = some a := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  refine ⟨k, ⟨⟨a, hk⟩, ?_⟩, hk⟩
  intro j hj he
  exact (not_le_of_gt hj) (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    he.trans hk⟩))

private theorem firstActiveRow_injective (rows : Fin n → Option (LiftedSignTest (Fin m)))
    {i j : Fin n} (hi : firstActiveRow rows i) (hj : firstActiveRow rows j)
    (h : rows i = rows j) : i = j := by
  obtain hlt | rfl | hgt := lt_trichotomy i j
  · exact False.elim (hj.2 i hlt h)
  · rfl
  · exact False.elim (hi.2 j hgt h.symm)

/-- The active-set indices and first-occurrence rows represent the same constraints. -/
noncomputable def activeRowEquiv (rows : Fin n → Option (LiftedSignTest (Fin m))) :
    {i // firstActiveRow rows i} ≃ {a // a ∈ addressedActiveSet rows} := by
  classical
  let asConstraint (i : {i // firstActiveRow rows i}) : {a // a ∈ addressedActiveSet rows} :=
    ⟨i.property.1.choose, (mem_addressedActiveSet_iff rows _).mpr ⟨i.val, i.property.1.choose_spec⟩⟩
  refine Equiv.ofBijective asConstraint ⟨?_, ?_⟩
  · intro i j he
    have hval := congrArg Subtype.val he
    apply Subtype.ext
    apply firstActiveRow_injective rows i.property j.property
    exact i.property.1.choose_spec.trans ((congrArg some hval).trans j.property.1.choose_spec.symm)
  · intro a
    obtain ⟨i, hi, hea⟩ := exists_firstActiveRow rows a.property
    refine ⟨⟨i, hi⟩, Subtype.ext ?_⟩
    exact Option.some.inj (hi.1.choose_spec.symm.trans hea)

/-- Reading the first row gives the constraint specified by the active-set equivalence. -/
theorem activeRowEquiv_row (rows : Fin n → Option (LiftedSignTest (Fin m)))
    (i : {i // firstActiveRow rows i}) :
    rows i.val = some (activeRowEquiv rows i).val :=
  i.property.1.choose_spec

end PolynomialSystems
