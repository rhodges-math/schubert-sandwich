import SchubertSandwich.Permanents.AllocationDeadlineBlocksArithmetic
import SchubertSandwich.Permanents.AllocationPrefixPolynomial
import SchubertSandwich.Permanents.ForcedAllocationJobs
import SchubertSandwich.Permanents.OrientationDegrees

/-! # Interval jobs associated with an ordered bipartite graph

An edge uses the interval between the final sites of its endpoint blocks.
The other jobs use prefixes, with the target indegree removed from the
last deadline of each block. Singleton jobs raise every capacity to two.
-/

noncomputable section

namespace Permanents

open scoped Classical BigOperators

/-- The exclusive upper endpoint of a vertex's block of twice the segment count many sites. -/
def orientationBlockEnd {V : ℕ} (s : ℕ) (vertex : Fin V) : ℕ :=
  (vertex.val + 1) * (2 * s)

/-- An edge job or one of the additional prefix jobs. -/
abbrev OrientationIntervalJob {V E : ℕ} (s : ℕ) (b : Fin V → ℕ) :=
  Fin E ⊕ DeadlineBlockJob s (fun _ => 0) b

/-- Edge intervals and the prefix intervals of the additional jobs. -/
def orientationIntervalAllowed {V E : ℕ} (s : ℕ)
    (endpoints : Fin E → Fin V × Fin V) (b : Fin V → ℕ) :
    OrientationIntervalJob (E := E) s b → Fin (V * (2 * s)) → Prop :=
  Sum.elim
    (fun edge site => orientationBlockEnd s (endpoints edge).1 ≤ site.val ∧
      site.val < orientationBlockEnd s (endpoints edge).2)
    (fun job site => site.val ≤ job.1.val)

/-- Original interval jobs together with one singleton job at every capacity-one site. -/
abbrev OrientationTwoJob {V E : ℕ} (s : ℕ) (b : Fin V → ℕ) :=
  OrientationIntervalJob (E := E) s b ⊕
    {site : Fin (V * (2 * s)) // deadlineBlockCapacity V s site = 1}

/-- The interval relation after raising all site capacities to two. -/
def orientationTwoAllowed {V E : ℕ} (s : ℕ)
    (endpoints : Fin E → Fin V × Fin V) (b : Fin V → ℕ) :
    OrientationTwoJob (E := E) s b → Fin (V * (2 * s)) → Prop :=
  forcedJobAllowed (orientationIntervalAllowed s endpoints b)
    (fun site => deadlineBlockCapacity V s site = 1)

/-- The lower bound of each original job interval. -/
def orientationIntervalLeft {V E : ℕ} (s : ℕ)
    (endpoints : Fin E → Fin V × Fin V) {b : Fin V → ℕ} :
    OrientationIntervalJob (E := E) s b → ℕ :=
  Sum.elim (fun edge => orientationBlockEnd s (endpoints edge).1) (fun _ => 0)

/-- The exclusive upper bound of each original job interval. -/
def orientationIntervalRight {V E : ℕ} (s : ℕ)
    (endpoints : Fin E → Fin V × Fin V) {b : Fin V → ℕ} :
    OrientationIntervalJob (E := E) s b → ℕ :=
  Sum.elim (fun edge => orientationBlockEnd s (endpoints edge).2) (fun job => job.1.val + 1)

/-- The lower bound after adding singleton intervals. -/
def orientationTwoLeft {V E : ℕ} (s : ℕ)
    (endpoints : Fin E → Fin V × Fin V) {b : Fin V → ℕ} :
    OrientationTwoJob (E := E) s b → ℕ :=
  Sum.elim (orientationIntervalLeft s endpoints) (fun job => job.val.val)

/-- The exclusive upper bound after adding singleton intervals. -/
def orientationTwoRight {V E : ℕ} (s : ℕ)
    (endpoints : Fin E → Fin V × Fin V) {b : Fin V → ℕ} :
    OrientationTwoJob (E := E) s b → ℕ :=
  Sum.elim (orientationIntervalRight s endpoints) (fun job => job.val.val + 1)

/-- Every final allowed-site set is exactly its displayed half-open integer interval. -/
theorem orientationTwoAllowed_iff {V E : ℕ} (s : ℕ)
    (endpoints : Fin E → Fin V × Fin V) (b : Fin V → ℕ)
    (job : OrientationTwoJob (E := E) s b) (site : Fin (V * (2 * s))) :
    orientationTwoAllowed s endpoints b job site ↔
      orientationTwoLeft s endpoints job ≤ site.val ∧
        site.val < orientationTwoRight s endpoints job := by
  cases job with
  | inl job =>
      cases job with
      | inl edge => rfl
      | inr job =>
          change site.val ≤ job.1.val ↔ 0 ≤ site.val ∧ site.val < job.1.val + 1
          omega
  | inr job =>
      change site = job.val ↔ job.val.val ≤ site.val ∧ site.val < job.val.val + 1
      rw [Fin.ext_iff]
      omega

/-- All exclusive upper interval endpoints lie within the site count. -/
theorem orientationTwoRight_le {V E : ℕ} (s : ℕ)
    (endpoints : Fin E → Fin V × Fin V) {b : Fin V → ℕ}
    (job : OrientationTwoJob (E := E) s b) :
    orientationTwoRight s endpoints job ≤ V * (2 * s) := by
  cases job with
  | inl job =>
      cases job with
      | inl edge => exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (endpoints edge).2.is_lt)
      | inr job => exact Nat.succ_le_of_lt job.1.is_lt
  | inr job => exact Nat.succ_le_of_lt job.val.is_lt

end Permanents
