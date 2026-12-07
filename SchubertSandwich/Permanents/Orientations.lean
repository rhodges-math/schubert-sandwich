import SchubertSandwich.Permanents.AllocationSlots
import Mathlib.Data.Fintype.BigOperators

/-! # Indegree-constrained orientations of labelled edges

An edge direction chooses one of its two endpoints as its head. Distinct parallel edges retain
separate labels, and the indegree is the number of labelled edges choosing a vertex.
-/

noncomputable section

namespace Permanents

open scoped Classical BigOperators

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- The head of an oriented labelled edge, with true selecting the second endpoint. -/
def orientationDestination (endpoints : E → V × V) (direction : E → Bool) (edge : E) : V :=
  if direction edge then (endpoints edge).2 else (endpoints edge).1

/-- The indegree of a vertex counts the labelled edges directed to it. -/
def orientationIndegree (endpoints : E → V × V) (direction : E → Bool) (vertex : V) : ℕ :=
  ∑ edge, if orientationDestination endpoints direction edge = vertex then 1 else 0

/-- Orientations having the prescribed target indegree at every vertex. -/
abbrev TargetOrientation (endpoints : E → V × V) (target : V → ℕ) :=
  {direction : E → Bool // ∀ vertex, orientationIndegree endpoints direction vertex = target vertex}

/-- The number of orientations meeting all target indegrees. -/
def orientationCount (endpoints : E → V × V) (target : V → ℕ) : ℕ :=
  Nat.card (TargetOrientation endpoints target)

/-- The indegree sum equals the number of labelled edges. -/
theorem sum_orientationIndegree (endpoints : E → V × V) (direction : E → Bool) :
    ∑ vertex, orientationIndegree endpoints direction vertex = Fintype.card E := by
  unfold orientationIndegree
  rw [Finset.sum_comm]
  simp

omit [Fintype V] in
/-- The indegree is the cardinality of the fibre of the head map. -/
theorem orientationIndegree_eq_card (endpoints : E → V × V) (direction : E → Bool)
    (vertex : V) : orientationIndegree endpoints direction vertex =
      Nat.card {edge // orientationDestination endpoints direction edge = vertex} := by
  rw [orientationIndegree, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]
  rfl

omit [Fintype V] [Fintype E] in
private theorem orientationDestination_decode (endpoints : E → V × V)
    (assignment : E → V)
    (hallowed : ∀ edge, assignment edge = (endpoints edge).1 ∨
      assignment edge = (endpoints edge).2) (edge : E) :
    orientationDestination endpoints
      (fun edge => decide (assignment edge = (endpoints edge).2)) edge = assignment edge := by
  unfold orientationDestination
  by_cases h : assignment edge = (endpoints edge).2
  · simp only [h, decide_true, ↓reduceIte]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ((hallowed edge).resolve_right h).symm

end Permanents
