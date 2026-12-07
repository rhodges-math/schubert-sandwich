import SchubertSandwich.Paper.PieriPositionLaws
import SchubertSandwich.FlagVarieties.TypeA.Permutations.ColumnPieri
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Data.List.FinRange

/-! # The permutations of the single-cycle Pieri construction

The initial values are the marked triples prescribed in Section 2.2. The target is obtained by
right multiplication by the one cycle through h and all a,b,g job triples.
-/

noncomputable section

namespace Sandwich

open Permanents Schubert.FinPermutation
open scoped Classical

/-- Order the three marks of a job as a,b,g instead of their initial value order a,g,b. -/
def pieriCycleTailEvent (m : ℕ) (index : Fin ((2 * m) * 3)) : PieriEvent m :=
  let ij := finProdFinEquiv.symm index
  .inl (ij.1, Equiv.swap (1 : Fin 3) 2 ij.2)

/-- The cycle (h,a₁,b₁,g₁,...,a_d,b_d,g_d), including its initial h. -/
def pieriCycleList (m : ℕ) : List (PieriEvent m) :=
  .inr (.inl 0) :: List.ofFn (pieriCycleTailEvent m)

/-- The relative cycle has one more position than three times the number of jobs. -/
theorem pieriCycleList_length (m : ℕ) : (pieriCycleList m).length = 3 * (2 * m) + 1 := by
  simp only [pieriCycleList, List.length_cons, List.length_ofFn]
  omega

/-- Every marked position occurs just once in the prescribed relative cycle. -/
theorem pieriCycleList_nodup (m : ℕ) : (pieriCycleList m).Nodup := by
  rw [pieriCycleList, List.nodup_cons]
  constructor
  · intro h
    obtain ⟨index, hindex⟩ := List.mem_ofFn.mp h
    exact Sum.inl_ne_inr hindex
  · apply List.nodup_ofFn.mpr
    intro left right h
    have hp := Sum.inl.inj h
    have hfirst := congrArg Prod.fst hp
    have hsecond := congrArg Prod.snd hp
    have hpair : finProdFinEquiv.symm left = finProdFinEquiv.symm right :=
      Prod.ext hfirst ((Equiv.swap (1 : Fin 3) 2).injective hsecond)
    exact finProdFinEquiv.symm.injective hpair

/-- Read the assigned initial value at each numbered event. -/
def pieriInitial {m : ℕ} (a : AllocationIntervals m) : Equiv.Perm (Fin (pieriRank m)) :=
  (pieriNumbering a).symm.trans (pieriEventValues m)

/-- The marked cycle in the numbered position set. -/
def pieriPositionCycle {m : ℕ} (a : AllocationIntervals m) : List (Fin (pieriRank m)) :=
  (pieriCycleList m).map (pieriNumbering a)

/-- The target is u multiplied on the right by the specified single cycle. -/
def pieriTarget {m : ℕ} (a : AllocationIntervals m) : Equiv.Perm (Fin (pieriRank m)) :=
  pieriInitial a * (pieriPositionCycle a).formPerm

/-- The cuts in the order consisting of the sites followed by the appended job triples. -/
def pieriCuts {m : ℕ} (a : AllocationIntervals m) : List (Fin (pieriRank m - 1)) :=
  List.ofFn (fun index : Fin (m + 2 * m) => pieriCut a (finSumFinEquiv.symm index))

/-- The cut list has one entry per site followed by one entry per job. -/
@[simp] theorem pieriCuts_length {m : ℕ} (a : AllocationIntervals m) :
    (pieriCuts a).length = m + 2 * m := List.length_ofFn

/-- The first block of the cut list reads the site cuts in site order. -/
theorem pieriCuts_get_site {m : ℕ} (a : AllocationIntervals m) (site : Fin m) :
    (pieriCuts a)[site.val]'(by rw [pieriCuts_length]; have := site.isLt; omega) =
      pieriCut a (.inl site) := by
  change (List.ofFn (fun index : Fin (m + 2 * m) =>
    pieriCut a (finSumFinEquiv.symm index)))[site.val]'
      (by simp only [List.length_ofFn]; have := site.isLt; omega) = _
  rw [List.getElem_ofFn]
  have hi : (⟨site.val, by have := site.isLt; omega⟩ : Fin (m + 2 * m)) =
      finSumFinEquiv (.inl site) := Fin.ext rfl
  rw [hi, Equiv.symm_apply_apply]

/-- The second block of the cut list reads the appended job cuts in job order. -/
theorem pieriCuts_get_tail {m : ℕ} (a : AllocationIntervals m) (job : Fin (2 * m)) :
    (pieriCuts a)[m + job.val]'(by rw [pieriCuts_length]; have := job.isLt; omega) =
      pieriCut a (.inr job) := by
  change (List.ofFn (fun index : Fin (m + 2 * m) =>
    pieriCut a (finSumFinEquiv.symm index)))[m + job.val]'
      (by simp only [List.length_ofFn]; have := job.isLt; omega) = _
  rw [List.getElem_ofFn]
  have hi : (⟨m + job.val, by have := job.isLt; omega⟩ : Fin (m + 2 * m)) =
      finSumFinEquiv (.inr job) := Fin.ext rfl
  rw [hi, Equiv.symm_apply_apply]

/-- The separated column product at the site and tail cuts. -/
def pieriColumnPermutation {m : ℕ} (a : AllocationIntervals m) : Equiv.Perm (Fin (pieriRank m)) :=
  ((pieriCuts a).map columnPieriFactor).prod

/-- The initial permutation has precisely the value assigned to each event. -/
theorem pieriInitial_at_event {m : ℕ} (a : AllocationIntervals m) (event : PieriEvent m) :
    pieriInitial a (pieriNumbering a event) = pieriEventValues m event := by
  exact congrArg (pieriEventValues m) ((pieriNumbering a).symm_apply_apply event)

/-- The first endpoint of job i carries value 3i in zero-based coordinates. -/
theorem pieriInitial_opening {m : ℕ} (a : AllocationIntervals m) (job : Fin (2 * m)) :
    (pieriInitial a (pieriOpening a job)).val = 3 * job.val := by
  rw [pieriOpening, pieriInitial_at_event, pieriEventValues_job]
  rfl

/-- The second endpoint of job i carries value 3i+2 in zero-based coordinates. -/
theorem pieriInitial_closing {m : ℕ} (a : AllocationIntervals m) (job : Fin (2 * m)) :
    (pieriInitial a (pieriClosing a job)).val = 3 * job.val + 2 := by
  rw [pieriClosing, pieriInitial_at_event, pieriEventValues_job]
  rfl

/-- The appended position g_i carries the unique value between the two endpoint values. -/
theorem pieriInitial_intermediate {m : ℕ} (a : AllocationIntervals m) (job : Fin (2 * m)) :
    (pieriInitial a (pieriIntermediate a job)).val = 3 * job.val + 1 := by
  rw [pieriIntermediate, pieriInitial_at_event, pieriEventValues_job]
  rfl

/-- The final position h carries the value immediately above all marked triples. -/
theorem pieriInitial_final {m : ℕ} (a : AllocationIntervals m) :
    (pieriInitial a (pieriFinal a)).val = 3 * (2 * m) := by
  rw [pieriFinal, pieriInitial_at_event, pieriEventValues_final]

/-- The relative target is exactly the form-permutation of the prescribed marked cycle. -/
theorem pieriInitial_inv_target {m : ℕ} (a : AllocationIntervals m) :
    (pieriInitial a)⁻¹ * pieriTarget a = (pieriPositionCycle a).formPerm := by
  exact inv_mul_cancel_left _ _

/-- Numbering the cycle events preserves their distinctness. -/
theorem pieriPositionCycle_nodup {m : ℕ} (a : AllocationIntervals m) :
    (pieriPositionCycle a).Nodup :=
  (pieriCycleList_nodup m).map (pieriNumbering a).injective

/-- The position cycle has the length specified in display (2.14). -/
theorem pieriPositionCycle_length {m : ℕ} (a : AllocationIntervals m) :
    (pieriPositionCycle a).length = 3 * (2 * m) + 1 := by
  rw [pieriPositionCycle, List.length_map, pieriCycleList_length]

/-- For a nonempty site set the relative target is one nontrivial cycle. -/
theorem pieriRelative_isCycle {m : ℕ} (a : AllocationIntervals m) (hm : 0 < m) :
    ((pieriInitial a)⁻¹ * pieriTarget a).IsCycle := by
  rw [pieriInitial_inv_target]
  exact List.isCycle_formPerm (pieriPositionCycle_nodup a) (by
    rw [pieriPositionCycle_length]
    omega)

/-- Every site or appended dummy position is fixed by the marked position cycle. -/
theorem pieriPositionCycle_dummy {m : ℕ} (a : AllocationIntervals m)
    (dummy : (Fin m × Fin 3) ⊕ (Fin (2 * m) × Fin 3)) :
    (pieriPositionCycle a).formPerm (pieriNumbering a (.inr (.inr dummy))) =
      pieriNumbering a (.inr (.inr dummy)) := by
  apply List.formPerm_apply_of_notMem
  intro h
  obtain ⟨event, hevent, heq⟩ := List.mem_map.mp h
  have heq' := (pieriNumbering a).injective heq
  subst event
  simp only [pieriCycleList, List.mem_cons, Sum.inr.injEq, Sum.inr_ne_inl, false_or,
    List.mem_ofFn] at hevent
  obtain ⟨index, hindex⟩ := hevent
  exact Sum.inl_ne_inr hindex

/-- The target keeps the initial value of every dummy position. -/
theorem pieriTarget_dummy {m : ℕ} (a : AllocationIntervals m)
    (dummy : (Fin m × Fin 3) ⊕ (Fin (2 * m) × Fin 3)) :
    pieriTarget a (pieriNumbering a (.inr (.inr dummy))) =
      pieriEventValues m (.inr (.inr dummy)) := by
  change pieriInitial a ((pieriPositionCycle a).formPerm
    (pieriNumbering a (.inr (.inr dummy)))) = _
  rw [pieriPositionCycle_dummy, pieriInitial_at_event]

end Sandwich
