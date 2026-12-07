import SchubertSandwich.Paper.IntervalMatchingPaths
import SchubertSandwich.Permanents.IntervalSpec
import SchubertSandwich.Permutations.Statistics.TranspositionCyclesPaths

/-! # Crossing chains count interval matchings

The relative target has 3k cycles on 4k positions. A path of k swaps must therefore join
cycles at every step, so each factor exchanges the two endpoints of one row. Every row
occurs because an omitted row would remain fixed, contrary to the target.
-/

noncomputable section

namespace Sandwich.IntervalEndpoints

open SchubertIntersections
open Permanents
open scoped Classical

private theorem rowEndpoint_moves {k : ℕ} (ends : IntervalEndpoints k) (slot : Fin k × Bool) :
    ends.target (ends.rowEndpoint slot) ≠ ends.initial (ends.rowEndpoint slot) := by
  obtain ⟨row, b⟩ := slot
  rw [ends.target_rowEndpoint]
  intro h
  have hne := congrArg Prod.snd
    (ends.rowEndpoint_injective (ends.initial.injective h))
  cases b <;> contradiction

private theorem edge_is_row_pair {k : ℕ} (ends : IntervalEndpoints k)
    {edges : Fin k → Fin (4 * k) × Fin (4 * k)}
    (path : MonkChain ends.cut ends.initial ends.target edges) (j : Fin k) :
    ∃ row : Fin k, edges j = (ends.rowEndpoint (row, false), ends.rowEndpoint (row, true)) := by
  have hprod : transpositionProduct edges = ends.initial⁻¹ * ends.target := by
    apply eq_inv_mul_iff_mul_eq.mpr
    exact (monkPathVertex_product ends.initial edges).symm.trans path.1
  have hcount : permutationCycleCount (transpositionProduct edges) = 4 * k - k := by
    rw [hprod, ends.target_relative_cycleCount]
    omega
  have hcycle := sameCycle_of_minimal_cycleCount edges
    (fun i => (path.2 i).1.ne) (by omega) hcount j
  rw [hprod] at hcycle
  rcases (ends.target_relative_sameCycle _ _).mp hcycle with hsame | ⟨row, b, hp, hq⟩
  · exact ((path.2 j).1.ne hsame).elim
  · cases b with
    | false => exact ⟨row, Prod.ext hp hq⟩
    | true =>
      have hordered := (path.2 j).1
      have hpq : ends.rowEndpoint (row, false) < ends.rowEndpoint (row, true) :=
        ends.opening_position_lt_closing row
      rw [hp, hq] at hordered
      exact (lt_asymm hpq hordered).elim

private theorem matchingEdges_injective {k : ℕ} (ends : IntervalEndpoints k) :
    Function.Injective ends.matchingEdges := by
  intro a b hab
  suffices hsymm : a.symm = b.symm by
    exact congrArg Equiv.symm hsymm
  apply Equiv.ext
  intro j
  have he := congrArg Prod.fst (congrFun hab j)
  exact congrArg Prod.fst (ends.rowEndpoint_injective he)

private theorem matchingEdges_surjectivity {k : ℕ} {A : Matrix (Fin k) (Fin k) Bool}
    (hinterval : IsIntervalMatrix A) (hnonempty : ∀ i, ∃ j, A i j = true)
    {edges : Fin k → Fin (4 * k) × Fin (4 * k)}
    (path : let ends := intervalEndpoints A hnonempty; MonkChain ends.cut ends.initial ends.target
      edges) :
    ∃ matching : PerfectMatching A, (intervalEndpoints A hnonempty).matchingEdges matching.val =
      edges := by
  let ends := intervalEndpoints A hnonempty
  choose row hrow using ends.edge_is_row_pair path
  have hendpoint (i : Fin k) (b : Bool) :
      transpositionEndpoint edges (i, b) = ends.rowEndpoint (row i, b) := by
    cases b with
    | false =>
      change (edges i).1 = ends.rowEndpoint (row i, false)
      rw [hrow i]
    | true =>
      change (edges i).2 = ends.rowEndpoint (row i, true)
      rw [hrow i]
  have hsurj : Function.Surjective row := by
    intro r
    by_contra hmissing
    have hfixed := monkPathVertex_apply_untouched ends.initial edges
      (ends.rowEndpoint (r, false)) k le_rfl (fun i _ b heq => ?_)
    · rw [path.1] at hfixed
      exact ends.rowEndpoint_moves (r, false) hfixed
    · rw [hendpoint i b] at heq
      have hroweq := congrArg Prod.fst (ends.rowEndpoint_injective heq)
      exact hmissing ⟨i, hroweq.symm⟩
  let columnToRow : Equiv.Perm (Fin k) :=
    Equiv.ofBijective row ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  have hc (j : Fin k) : columnToRow j = row j := rfl
  have hallowed (j : Fin k) : A (row j) j = true := by
    have hstep := path.2 j
    have hleft := hstep.2.1
    have hright := hstep.2.2.1
    rw [hrow j] at hleft hright
    exact (intervalEndpoints_iff hinterval hnonempty (row j) j).mpr
      ((ends.endpoints_cross_cut_iff (row j) j).mp ⟨hleft, hright⟩)
  have hgood (i : Fin k) : A i (columnToRow.symm i) = true := by
    simpa only [← hc, Equiv.apply_symm_apply] using hallowed (columnToRow.symm i)
  refine ⟨⟨columnToRow.symm, hgood⟩, ?_⟩
  funext j
  change (ends.rowEndpoint (columnToRow j, false), ends.rowEndpoint (columnToRow j, true)) = edges j
  rw [hc, hrow j]

/-- The scanning construction gives a bijection between matchings and ordered crossing paths. -/
def intervalMatchingEquiv {k : ℕ} {A : Matrix (Fin k) (Fin k) Bool}
    (hinterval : IsIntervalMatrix A) (hnonempty : ∀ i, ∃ j, A i j = true) :
    let ends := intervalEndpoints A hnonempty
    PerfectMatching A ≃ {edges : Fin k → Fin (4 * k) × Fin (4 * k) //
      MonkChain ends.cut ends.initial ends.target edges} :=
  Equiv.ofBijective
    (fun matching => ⟨(intervalEndpoints A hnonempty).matchingEdges matching.val,
      matchingEdges_chain hinterval hnonempty matching⟩)
    ⟨fun _ _ h => Subtype.ext ((intervalEndpoints A hnonempty).matchingEdges_injective
      (congrArg Subtype.val h)), fun path => by
      obtain ⟨matching, h⟩ := matchingEdges_surjectivity hinterval hnonempty path.property
      exact ⟨matching, Subtype.ext h⟩⟩

/-- At each cut the exchanged endpoints belong to the unique job assigned to that site. -/
def intervalAllocationEquiv {k : ℕ} {A : Matrix (Fin k) (Fin k) Bool}
    (hinterval : IsIntervalMatrix A) (hnonempty : ∀ i, ∃ j, A i j = true) :
    let ends := intervalEndpoints A hnonempty
    MatrixUnitAllocation A ≃ {edges : Fin k → Fin (4 * k) × Fin (4 * k) //
      MonkChain ends.cut ends.initial ends.target edges} :=
  (matrixUnitAllocationEquiv A).trans (intervalMatchingEquiv hinterval hnonempty)

/-- The permanent equals the count of the constructed chains through the capacity-one instance. -/
theorem permanent01_eq_card_intervalChains {k : ℕ} {A : Matrix (Fin k) (Fin k) Bool}
    (hinterval : IsIntervalMatrix A) (hnonempty : ∀ i, ∃ j, A i j = true) :
    let ends := intervalEndpoints A hnonempty
    permanent01 A = Fintype.card {edges : Fin k → Fin (4 * k) × Fin (4 * k) //
      MonkChain ends.cut ends.initial ends.target edges} := by
  classical
  simp only [permanent01_eq_unitAllocations, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (intervalAllocationEquiv hinterval hnonempty)

end Sandwich.IntervalEndpoints
