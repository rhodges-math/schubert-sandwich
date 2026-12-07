import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Finite counts of open and closed events

Counts of finitely many closed events are upper semicontinuous, while counts of open events
are lower semicontinuous. Bounds on a dense collection of targets therefore extend to its closure.
-/

namespace CubeCovers

open Set
open scoped Classical

variable {ι X : Type*}

/-- The number of events in a finite family that contain a target. -/
noncomputable def eventCount (events : ι → Set X) (witnesses : Finset ι) (x : X) : ℕ :=
  ∑ i ∈ witnesses, (events i).indicator (fun _ => 1) x

/-- The indicator sum agrees with the cardinality of the accepted witnesses. -/
theorem eventCount_eq_card (events : ι → Set X) (witnesses : Finset ι) (x : X) :
    eventCount events witnesses x = (witnesses.filter (fun i => x ∈ events i)).card := by
  classical
  simp [eventCount, Set.indicator_apply]

variable [TopologicalSpace X]

/-- Counts of finitely many closed events are upper semicontinuous. -/
theorem upperSemicontinuous_eventCount {events : ι → Set X} {witnesses : Finset ι}
    (hclosed : ∀ i ∈ witnesses, IsClosed (events i)) :
    UpperSemicontinuous (eventCount events witnesses) :=
  upperSemicontinuous_sum fun i hi => (hclosed i hi).upperSemicontinuous_indicator
    (Nat.zero_le 1)

/-- Counts of finitely many open events are lower semicontinuous. -/
theorem lowerSemicontinuous_eventCount {events : ι → Set X} {witnesses : Finset ι}
    (hopen : ∀ i ∈ witnesses, IsOpen (events i)) :
    LowerSemicontinuous (eventCount events witnesses) :=
  lowerSemicontinuous_sum fun i hi => (hopen i hi).lowerSemicontinuous_indicator
    (Nat.zero_le 1)

/-- A lower bound for closed-event counts extends to the closure of the target set. -/
theorem le_eventCount_on_closure {events : ι → Set X} {witnesses : Finset ι}
    {generic : Set X} {c : ℕ} (hclosed : ∀ i ∈ witnesses, IsClosed (events i))
    (hbound : ∀ x ∈ generic, c ≤ eventCount events witnesses x) :
    ∀ x ∈ closure generic, c ≤ eventCount events witnesses x :=
  closure_minimal hbound ((upperSemicontinuous_eventCount hclosed).isClosed_preimage c)

/-- An upper bound for open-event counts extends to the closure of the target set. -/
theorem eventCount_le_on_closure {events : ι → Set X} {witnesses : Finset ι}
    {generic : Set X} {c : ℕ} (hopen : ∀ i ∈ witnesses, IsOpen (events i))
    (hbound : ∀ x ∈ generic, eventCount events witnesses x ≤ c) :
    ∀ x ∈ closure generic, eventCount events witnesses x ≤ c :=
  closure_minimal hbound ((lowerSemicontinuous_eventCount hopen).isClosed_preimage c)

/-- Open lower events and closed upper events preserve simultaneous bounds under closure. -/
theorem eventCount_bounds_on_closure {lower upper : ι → Set X} {witnesses : Finset ι}
    {generic : Set X} {c : ℕ} (hopen : ∀ i ∈ witnesses, IsOpen (lower i))
    (hclosed : ∀ i ∈ witnesses, IsClosed (upper i))
    (hbound : ∀ x ∈ generic,
      eventCount lower witnesses x ≤ c ∧ c ≤ eventCount upper witnesses x) :
    ∀ x ∈ closure generic,
      eventCount lower witnesses x ≤ c ∧ c ≤ eventCount upper witnesses x := by
  intro x hx
  exact ⟨eventCount_le_on_closure hopen (fun y hy => (hbound y hy).1) x hx,
    le_eventCount_on_closure hclosed (fun y hy => (hbound y hy).2) x hx⟩

end CubeCovers
