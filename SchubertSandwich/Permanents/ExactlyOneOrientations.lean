import SchubertSandwich.Permanents.ValiantClauseSystem
import SchubertSandwich.Permanents.ValiantOccurrenceRanks
import SchubertSandwich.Permanents.Orientations
import Mathlib.Tactic

/-! # The labelled orientation graph of an exactly-one system

Every variable has one cyclic pair of endpoints per occurrence, or one pair when unused.
Doubled paths join the paired endpoints, while constraint incidences encode the literal signs.
-/

noncomputable section

namespace Permanents

open scoped Classical BigOperators

namespace ClauseSystem

variable {variableCount clauseCount occurrenceCount : ℕ}

/-- Each constraint has exactly one true literal occurrence. -/
def ExactSatisfies (system : ClauseSystem variableCount clauseCount occurrenceCount)
    (assignment : Fin variableCount → Bool) : Prop :=
  ∀ clause, (∑ occurrence, if system.clause occurrence = clause ∧
    assignment (system.var occurrence) = system.sign occurrence then 1 else 0) = (1 : ℕ)

/-- Exactly-one assignments include a free bit for every explicitly listed unused variable. -/
def exactCount (system : ClauseSystem variableCount clauseCount occurrenceCount) : ℕ :=
  Nat.card {assignment : Fin variableCount → Bool // system.ExactSatisfies assignment}

/-- The cyclic endpoint pairs of a variable, padded to one pair for an unused variable. -/
abbrev VariablePair (system : ClauseSystem variableCount clauseCount occurrenceCount) :=
  Σ var : Fin variableCount, Fin (max (fibreCount system.var var) 1)

/-- Variables without literal occurrences get a separate target-one vertex. -/
abbrev UnusedVariable (system : ClauseSystem variableCount clauseCount occurrenceCount) :=
  {var : Fin variableCount // fibreCount system.var var = 0}

/-- Constraint vertices, paired endpoints, path interiors and unused-variable vertices. -/
abbrev OrientationVertex (system : ClauseSystem variableCount clauseCount occurrenceCount)
    (segments : ℕ) :=
  (Fin clauseCount × Bool) ⊕ ((system.VariablePair × Bool) ⊕
    ((system.VariablePair × Fin (segments - 1)) ⊕ system.UnusedVariable))

/-- Doubled segment edges, cyclic linking edges, constraint incidences and unused incidences. -/
abbrev OrientationEdge (system : ClauseSystem variableCount clauseCount occurrenceCount)
    (segments : ℕ) :=
  ((system.VariablePair × Fin segments) × Bool) ⊕
    (system.VariablePair ⊕ ((Fin occurrenceCount × Bool) ⊕ (system.UnusedVariable × Bool)))

/-- The endpoint pair belonging to an occurrence at its rank within the variable's fibre. -/
def occurrencePair (system : ClauseSystem variableCount clauseCount occurrenceCount)
    (occurrence : Fin occurrenceCount) : system.VariablePair :=
  let rank := fibreRankEquiv system.var (system.var occurrence) ⟨occurrence, rfl⟩
  ⟨system.var occurrence, ⟨rank.val, rank.isLt.trans_le (Nat.le_max_left _ _)⟩⟩

/-- The next endpoint pair in the variable's cyclic occurrence order. -/
def nextVariablePair (system : ClauseSystem variableCount clauseCount occurrenceCount)
    (pair : system.VariablePair) : system.VariablePair :=
  ⟨pair.1, ⟨(pair.2.val + 1) % max (fibreCount system.var pair.1) 1,
    Nat.mod_lt _ (lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _))⟩⟩

/-- The one endpoint pair retained for an unused variable. -/
def unusedPair (system : ClauseSystem variableCount clauseCount occurrenceCount)
    (var : system.UnusedVariable) : system.VariablePair :=
  ⟨var.val, ⟨0, lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _)⟩⟩

/-- A vertex at a level of the doubled path from its A endpoint to its B endpoint. -/
def orientationPathVertex (system : ClauseSystem variableCount clauseCount occurrenceCount)
    (segments : ℕ) (pair : system.VariablePair) (level : Fin (segments + 1)) :
    system.OrientationVertex segments :=
  if hzero : level.val = 0 then .inr (.inl (pair, false))
  else if hlast : level.val = segments then .inr (.inl (pair, true))
  else .inr (.inr (.inl (pair, ⟨level.val - 1, by have := level.isLt; omega⟩)))

/-- The endpoints of every labelled edge in the pre-subdivision multigraph. -/
def orientationEndpoints (system : ClauseSystem variableCount clauseCount occurrenceCount)
    (segments : ℕ) :
    system.OrientationEdge segments →
      system.OrientationVertex segments × system.OrientationVertex segments
  | .inl ((pair, segment), _) =>
      (system.orientationPathVertex segments pair ⟨segment.val, by omega⟩,
        system.orientationPathVertex segments pair ⟨segment.val + 1, by omega⟩)
  | .inr (.inl pair) =>
      (.inr (.inl (pair, false)), .inr (.inl (system.nextVariablePair pair, true)))
  | .inr (.inr (.inl (occurrence, side))) =>
      (.inr (.inl (system.occurrencePair occurrence, side)),
        .inl (system.clause occurrence, if system.sign occurrence then side else !side))
  | .inr (.inr (.inr (var, side))) =>
      (.inr (.inl (system.unusedPair var, side)), .inr (.inr (.inr var)))

/-- Targets are two at path vertices, one at each first constraint vertex, and arity minus one
at the second constraint vertex; unused-variable vertices have target one. -/
def orientationTargets (system : ClauseSystem variableCount clauseCount occurrenceCount)
    (segments : ℕ) :
    system.OrientationVertex segments → ℕ
  | .inl (clause, side) => if side then fibreCount system.clause clause - 1 else 1
  | .inr (.inl _) => 2
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr _)) => 1

/-- The orientation problem before subdividing the labelled multigraph edges. -/
abbrev ExactOrientation (system : ClauseSystem variableCount clauseCount occurrenceCount)
    (segments : ℕ) :=
  TargetOrientation (system.orientationEndpoints segments) (system.orientationTargets segments)

end ClauseSystem

end Permanents
