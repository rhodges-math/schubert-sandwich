import SchubertSandwich.Permanents.OrientationFibreReads

/-! # Integer addresses for the labelled orientation multigraph

The wire pairs the bounded exactly-one formula with the unary segment count. Vertices and
edges use consecutive blocks in the order of their finite constructors. Each indexed
variable fibre is padded to one pair when no literal uses that variable.
-/

noncomputable section

namespace Permanents

open Complexity
open scoped BigOperators

/-- The clause record of the bounded input formula. -/
def orientationWireFormula (wire : List Bool) : List Bool := pairSnd (pairFst wire)

/-- The number of segments on each doubled path. -/
def orientationWireSegments (wire : List Bool) : ℕ := (pairSnd wire).length

/-- The number of variables declared in the bounded formula wire. -/
def orientationWireVariables (wire : List Bool) : ℕ := (pairFst (pairFst wire)).length

/-- The number of constraint clauses. -/
def orientationWireClauses (wire : List Bool) : ℕ := cnfClauseCount (orientationWireFormula wire)

/-- The number of literal occurrences, including repetitions. -/
def orientationWireOccurrences (wire : List Bool) : ℕ :=
  cnfLiteralCount (orientationWireFormula wire)

/-- Variable label of one literal occurrence. -/
def orientationWireVar (wire : List Bool) (i : ℕ) : ℕ :=
  cnfLiteralVariable (orientationWireFormula wire) i

/-- Clause label of one literal occurrence. -/
def orientationWireClause (wire : List Bool) (i : ℕ) : ℕ :=
  cnfLiteralClause (orientationWireFormula wire) i

/-- Boolean sign of one literal occurrence. -/
def orientationWireSign (wire : List Bool) (i : ℕ) : Bool :=
  cnfLiteralSign (orientationWireFormula wire) i

/-- The number of occurrences of a specified variable. -/
def orientationWireVarCount (wire : List Bool) (v : ℕ) : ℕ :=
  rawFibreCount (orientationWireOccurrences wire) (orientationWireVar wire) v

/-- The arity of a specified constraint. -/
def orientationWireClauseCount (wire : List Bool) (c : ℕ) : ℕ :=
  rawFibreCount (orientationWireOccurrences wire) (orientationWireClause wire) c

/-- The number of preceding occurrences of the same variable. -/
def orientationWireFibreRank (wire : List Bool) (i : ℕ) : ℕ :=
  rawFibreCount i (orientationWireVar wire) (orientationWireVar wire i)

/-- The first pair ordinal belonging to a given variable. -/
def orientationWirePairOffset (wire : List Bool) (v : ℕ) : ℕ :=
  paddedFibrePrefix v (orientationWireOccurrences wire) (orientationWireVar wire)

/-- The number of padded variable pairs. -/
def orientationWirePairs (wire : List Bool) : ℕ :=
  orientationWirePairOffset wire (orientationWireVariables wire)

/-- The number of unused variables strictly before the requested variable. -/
def orientationWireUnusedRank (wire : List Bool) (v : ℕ) : ℕ :=
  ((Finset.range v).filter fun i => orientationWireVarCount wire i = 0).card

/-- The number of variables not used by any clause. -/
def orientationWireUnused (wire : List Bool) : ℕ :=
  orientationWireUnusedRank wire (orientationWireVariables wire)

/-- The variable whose padded pair block contains the given ordinal. -/
def orientationWirePairVar (wire : List Bool) (p : ℕ) : ℕ :=
  ∑ v ∈ Finset.range (orientationWireVariables wire),
    if orientationWirePairOffset wire v ≤ p ∧ p < orientationWirePairOffset wire (v + 1)
    then v else 0

/-- The position of a pair inside its variable block. -/
def orientationWirePairRank (wire : List Bool) (p : ℕ) : ℕ :=
  p - orientationWirePairOffset wire (orientationWirePairVar wire p)

/-- Unused variables are numbered in increasing variable order. -/
def orientationWireUnusedVar (wire : List Bool) (i : ℕ) : ℕ :=
  ∑ v ∈ Finset.range (orientationWireVariables wire),
    if orientationWireVarCount wire v = 0 ∧ orientationWireUnusedRank wire v = i
    then v else 0

/-- Move one step around the padded pair list of the same variable. -/
def orientationWireNextPair (wire : List Bool) (p : ℕ) : ℕ :=
  let v := orientationWirePairVar wire p
  orientationWirePairOffset wire v + (orientationWirePairRank wire p + 1) %
    max (orientationWireVarCount wire v) 1

/-- The pair associated with the literal's increasing rank within its variable fibre. -/
def orientationWireOccPair (wire : List Bool) (i : ℕ) : ℕ :=
  orientationWirePairOffset wire (orientationWireVar wire i) + orientationWireFibreRank wire i

/-- The address of one side of a constraint. -/
def orientationWireConstraint (clause side : ℕ) : ℕ := 2 * clause + side

/-- The address of one of the paired variable endpoints. -/
def orientationWirePairAddress (wire : List Bool) (p side : ℕ) : ℕ :=
  2 * orientationWireClauses wire + 2 * p + side

/-- The address of an internal path vertex given its zero-based internal level. -/
def orientationWireInnerAddress (wire : List Bool) (p level : ℕ) : ℕ :=
  2 * orientationWireClauses wire + 2 * orientationWirePairs wire +
    p * (orientationWireSegments wire - 1) + level

/-- The address of an unused-variable vertex. -/
def orientationWireUnusedAddress (wire : List Bool) (i : ℕ) : ℕ :=
  orientationWireInnerAddress wire (orientationWirePairs wire) 0 + i

/-- The path endpoints are the variable pair and the intermediate levels are internal vertices. -/
def orientationWirePathAddress (wire : List Bool) (p level : ℕ) : ℕ :=
  if level = 0 then orientationWirePairAddress wire p 0
  else if level = orientationWireSegments wire then orientationWirePairAddress wire p 1
  else orientationWireInnerAddress wire p (level - 1)

/-- The total number of vertices in the four consecutive address blocks. -/
def orientationWireVertices (wire : List Bool) : ℕ :=
  orientationWireUnusedAddress wire (orientationWireUnused wire)

/-- The first cyclic edge follows the doubled segment edges. -/
def orientationWireCyclicStart (wire : List Bool) : ℕ :=
  2 * orientationWireSegments wire * orientationWirePairs wire

/-- The first occurrence incidence follows all cyclic edges. -/
def orientationWireIncidenceStart (wire : List Bool) : ℕ :=
  orientationWireCyclicStart wire + orientationWirePairs wire

/-- The first unused-variable incidence follows all occurrence incidences. -/
def orientationWireUnusedStart (wire : List Bool) : ℕ :=
  orientationWireIncidenceStart wire + 2 * orientationWireOccurrences wire

/-- The total number of labelled graph edges. -/
def orientationWireEdges (wire : List Bool) : ℕ :=
  orientationWireUnusedStart wire + 2 * orientationWireUnused wire

/-- Read either endpoint, with false selecting the first and true selecting the second. -/
def orientationWireEndpoint (right : Bool) (wire : List Bool) (e : ℕ) : ℕ :=
  if e < orientationWireCyclicStart wire then
    let span := 2 * orientationWireSegments wire
    orientationWirePathAddress wire (e / span) (e % span / 2 + right.toNat)
  else if e < orientationWireIncidenceStart wire then
    let p := e - orientationWireCyclicStart wire
    if right then orientationWirePairAddress wire (orientationWireNextPair wire p) 1
    else orientationWirePairAddress wire p 0
  else if e < orientationWireUnusedStart wire then
    let offset := e - orientationWireIncidenceStart wire
    let i := offset / 2
    let side := offset % 2
    if right then orientationWireConstraint (orientationWireClause wire i)
      (if orientationWireSign wire i then side else 1 - side)
    else orientationWirePairAddress wire (orientationWireOccPair wire i) side
  else
    let offset := e - orientationWireUnusedStart wire
    let i := offset / 2
    let side := offset % 2
    if right then orientationWireUnusedAddress wire i
    else orientationWirePairAddress wire
      (orientationWirePairOffset wire (orientationWireUnusedVar wire i)) side

/-- Constraint sides have complementary targets, and all pair and internal vertices target two. -/
def orientationWireTarget (wire : List Bool) (vertex : ℕ) : ℕ :=
  if vertex < 2 * orientationWireClauses wire then
    if vertex % 2 = 0 then 1 else orientationWireClauseCount wire (vertex / 2) - 1
  else if vertex < orientationWireUnusedAddress wire 0 then 2 else 1

end Permanents
