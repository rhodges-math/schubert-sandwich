import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith

/-! # Ordered sections between consecutive roots -/

namespace RealAlgebraicSets

open Set

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {r : ℕ}

/-- The sector with exactly the designated number of roots below it. -/
def rootSector (roots : Fin r → K) (a : Fin (r + 1)) : Set K :=
  {x | (∀ i : Fin r, i.val < a.val → roots i < x) ∧
    ∀ i : Fin r, a.val ≤ i.val → x < roots i}

omit [Field K] [IsStrictOrderedRing K] in
/-- Sectors are order intervals. -/
theorem rootSector_ordConnected (roots : Fin r → K) (a : Fin (r + 1)) :
    (rootSector roots a).OrdConnected := by
  constructor
  intro x hx y hy z hz
  exact ⟨fun i hi => (hx.1 i hi).trans_le hz.1, fun i hi => hz.2.trans_lt (hy.2 i hi)⟩

omit [Field K] [IsStrictOrderedRing K] in
/-- No root belongs to a sector. -/
theorem root_not_mem_sector (roots : Fin r → K) (a : Fin (r + 1)) (i : Fin r) :
    roots i ∉ rootSector roots a := by
  intro h
  rcases lt_or_ge i.val a.val with hlt | hge
  · exact (lt_irrefl _) (h.1 i hlt)
  · exact (lt_irrefl _) (h.2 i hge)

omit [Field K] [IsStrictOrderedRing K] in
/-- Every value outside the ordered roots lies in one of the sectors. -/
theorem exists_mem_sector_of_not_root {roots : Fin r → K} (hr : StrictMono roots)
    (x : K) (hx : ∀ i, x ≠ roots i) : ∃ a : Fin (r + 1), x ∈ rootSector roots a := by
  classical
  let s := Finset.univ.filter fun i : Fin r => x < roots i
  by_cases hs : s.Nonempty
  · let j := s.min' hs
    have hj : x < roots j := (Finset.mem_filter.mp (s.min'_mem hs)).2
    refine ⟨j.castSucc, fun i hi => ?_, fun i hi => ?_⟩
    · have h' : ¬x < roots i := fun h =>
        (not_le_of_gt (show i < j from hi)) (s.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          h⟩))
      exact lt_of_le_of_ne (le_of_not_gt h') (hx i).symm
    · exact hj.trans_le (hr.monotone (show j ≤ i from hi))
  · refine ⟨Fin.last r, fun i _ => ?_, fun i hi => ?_⟩
    · have h' : ¬x < roots i := fun h =>
        hs ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
      exact lt_of_le_of_ne (le_of_not_gt h') (hx i).symm
    · exact (not_le_of_gt i.isLt hi).elim

/-- A point within a sector, using midpoints for bounded gaps and
unit offsets for the two unbounded gaps. -/
noncomputable def rootSectorSection (roots : Fin r → K) (a : Fin (r + 1)) : K :=
  if h₀ : a.val = 0 then
    if h : 0 < r then roots ⟨0, h⟩ - 1 else 0
  else
    let low := roots ⟨a.val - 1, by omega⟩
    if h : a.val < r then (low + roots ⟨a.val, h⟩) / 2 else low + 1

/-- The designated section point belongs to its sector. -/
theorem rootSectorSection_mem {roots : Fin r → K} (hr : StrictMono roots) (a : Fin (r + 1)) :
    rootSectorSection roots a ∈ rootSector roots a := by
  classical
  unfold rootSectorSection
  split
  · rename_i hz
    split
    · rename_i hp
      refine ⟨fun i hi => (by omega : False).elim, fun i hi => ?_⟩
      exact (sub_lt_self _ zero_lt_one).trans_le
        (hr.monotone (show (⟨0, hp⟩ : Fin r) ≤ i from Nat.zero_le _))
    · rename_i hn
      exact ⟨fun i hi => (by omega : False).elim, fun i hi =>
        (by have := i.isLt; omega : False).elim⟩
  · rename_i hz
    split
    · rename_i hr'
      let l : Fin r := ⟨a.val - 1, by omega⟩
      let u : Fin r := ⟨a.val, hr'⟩
      have hlu : roots l < roots u := hr (show l < u from by change a.val - 1 < a.val; omega)
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have h₁ : roots i ≤ roots l :=
          hr.monotone (show i ≤ l from by change i.val ≤ a.val - 1; omega)
        change roots i < (roots l + roots u) / 2
        linarith
      · have h₁ : roots u ≤ roots i := hr.monotone hi
        change (roots l + roots u) / 2 < roots i
        linarith
    · rename_i hr'
      let l : Fin r := ⟨a.val - 1, by omega⟩
      refine ⟨fun i hi => ?_, fun i hi => (by have := i.isLt; omega : False).elim⟩
      have h₁ : roots i ≤ roots l :=
        hr.monotone (show i ≤ l from by change i.val ≤ a.val - 1; omega)
      exact h₁.trans_lt (lt_add_of_pos_right _ zero_lt_one)

/-- A fixed sector's section varies continuously with its endpoints. -/
theorem continuousOn_rootSectorSection [TopologicalSpace K] [OrderTopology K]
    {A : Type*} [TopologicalSpace A] {S : Set A} (roots : A → Fin r → K)
    (hroot : ∀ i, ContinuousOn (fun x => roots x i) S) (a : Fin (r + 1)) :
    ContinuousOn (fun x => rootSectorSection (roots x) a) S := by
  by_cases h₀ : a.val = 0
  · by_cases h : 0 < r
    · simp only [rootSectorSection, dite_eq_left h₀, dite_eq_left h]
      exact (hroot ⟨0, h⟩).sub (continuousOn_const (c := (1 : K)))
    · simpa only [rootSectorSection, dite_eq_left h₀, dite_eq_right h] using
        (continuousOn_const : ContinuousOn (fun _ : A => (0 : K)) S)
  · let l : Fin r := ⟨a.val - 1, by omega⟩
    by_cases h : a.val < r
    · simp only [rootSectorSection, dite_eq_right h₀, dite_eq_left h]
      exact ((hroot l).add (hroot ⟨a.val, h⟩)).div_const 2
    · simp only [rootSectorSection, dite_eq_right h₀, dite_eq_right h]
      exact (hroot l).add (continuousOn_const (c := (1 : K)))

end RealAlgebraicSets
