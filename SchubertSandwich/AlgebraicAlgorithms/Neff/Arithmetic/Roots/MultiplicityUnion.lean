import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Roots.MultiplicityLayers

/-! # The finite union of squarefree layers records exact multiplicity -/

namespace PolynomialSystems

open Polynomial Finset
open scoped Polynomial BigOperators

private theorem count_finset_multisetSum {α β : Type*} [DecidableEq β] (s : Finset α)
    (value : α → Multiset β) (z : β) :
    (∑ i ∈ s, value i).count z = ∑ i ∈ s, (value i).count z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih]

/-- Taking one occurrence in each surviving layer recovers the original root
multiset after any embedding into a field of characteristic zero. -/
theorem sum_derivativePrefixLayer_roots_map {K L : Type*} [Field K] [Field L]
    [CharZero K] [CharZero L] [DecidableEq K] [DecidableEq L]
    (f : K →+* L) {p : K[X]} (hp : p ≠ 0) :
    (∑ j ∈ range p.natDegree, ((derivativePrefixLayer p (j + 1)).map f).roots) =
      (p.map f).roots := by
  classical
  ext z
  rw [count_finset_multisetSum, count_roots]
  let n := p.natDegree
  let m := (p.map f).rootMultiplicity z
  have hmn : m ≤ n := by
    change (p.map f).rootMultiplicity z ≤ p.natDegree
    rw [← count_roots]
    exact (Multiset.count_le_card _ _).trans ((Polynomial.card_roots' _).trans
      (natDegree_map_eq_of_injective f.injective p).le)
  let val : ℕ → ℕ := fun j => if j < m then 1 else 0
  have hcount : (∑ j ∈ range n, ((derivativePrefixLayer p (j + 1)).map f).roots.count z) =
      ∑ j ∈ range n, val j := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j + 1 ≤ p.natDegree := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    rw [count_roots, derivativeLayer_rootMultiplicity_map f hp (Nat.zero_lt_succ j) hj']
    rfl
  rw [hcount]
  calc
    _ = ∑ j ∈ range m, val j := by
      symm
      apply Finset.sum_subset (Finset.range_mono hmn)
      intro j _ hj
      exact ite_eq_right (fun h => hj (Finset.mem_range.mpr h))
    _ = ∑ _ ∈ range m, 1 := Finset.sum_congr rfl fun _ hj => ite_eq_left (Finset.mem_range.mp hj)
    _ = m := by simp

end PolynomialSystems
