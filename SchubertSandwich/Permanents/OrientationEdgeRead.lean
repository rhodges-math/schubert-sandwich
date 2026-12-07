import SchubertSandwich.Permanents.OrientationPairRead

/-! # Polynomial-time orientation graph addresses

The graph vertices and labelled edges occupy consecutive arithmetic
blocks. Each endpoint is obtained from a block test, quotient/remainder
indices, and the corresponding formula-fibre reader.
-/

namespace Permanents

open Complexity

/-- A constraint-side address is unary polynomial-time in its two indices. -/
theorem orientationWireConstraint_unary {C S : List Bool → ℕ}
    (hC : UnaryFn C) (hS : UnaryFn S) :
    UnaryFn fun z => orientationWireConstraint (C z) (S z) :=
  ((UnaryFn.const 2).mul hC).add hS

/-- A paired variable endpoint has a unary polynomial-time address. -/
theorem orientationWirePairAddress_unary {Z : List Bool → List Bool}
    {P S : List Bool → ℕ} (hZ : Z ∈ FP) (hP : UnaryFn P) (hS : UnaryFn S) :
    UnaryFn fun z => orientationWirePairAddress (Z z) (P z) (S z) :=
  (((UnaryFn.const 2).mul (orientationWireClauses_unary hZ)).add
    ((UnaryFn.const 2).mul hP)).add hS

/-- An internal doubled-path vertex has a unary polynomial-time address. -/
theorem orientationWireInnerAddress_unary {Z : List Bool → List Bool}
    {P L : List Bool → ℕ} (hZ : Z ∈ FP) (hP : UnaryFn P) (hL : UnaryFn L) :
    UnaryFn fun z => orientationWireInnerAddress (Z z) (P z) (L z) :=
  ((((UnaryFn.const 2).mul (orientationWireClauses_unary hZ)).add
    ((UnaryFn.const 2).mul (orientationWirePairs_unary hZ))).add
      (hP.mul ((orientationWireSegments_unary hZ).sub (UnaryFn.const 1)))).add hL

/-- An unused-variable vertex has a unary polynomial-time address. -/
theorem orientationWireUnusedAddress_unary {Z : List Bool → List Bool}
    {I : List Bool → ℕ} (hZ : Z ∈ FP) (hI : UnaryFn I) :
    UnaryFn fun z => orientationWireUnusedAddress (Z z) (I z) :=
  (orientationWireInnerAddress_unary hZ (orientationWirePairs_unary hZ)
    (UnaryFn.const 0)).add hI

/-- All three parts of a doubled path have unary polynomial-time vertex addresses. -/
theorem orientationWirePathAddress_unary {Z : List Bool → List Bool}
    {P L : List Bool → ℕ} (hZ : Z ∈ FP) (hP : UnaryFn P) (hL : UnaryFn L) :
    UnaryFn fun z => orientationWirePathAddress (Z z) (P z) (L z) :=
  UnaryFn.ite (FPPred.eq hL (UnaryFn.const 0))
    (orientationWirePairAddress_unary hZ hP (UnaryFn.const 0))
    (UnaryFn.ite (FPPred.eq hL (orientationWireSegments_unary hZ))
      (orientationWirePairAddress_unary hZ hP (UnaryFn.const 1))
      (orientationWireInnerAddress_unary hZ hP (hL.sub (UnaryFn.const 1))))

/-- The total number of vertices is computable in unary polynomial time. -/
theorem orientationWireVertices_unary {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    UnaryFn fun z => orientationWireVertices (Z z) :=
  orientationWireUnusedAddress_unary hZ (orientationWireUnused_unary hZ)

/-- The first cyclic edge follows the doubled-path edge block. -/
theorem orientationWireCyclicStart_unary {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    UnaryFn fun z => orientationWireCyclicStart (Z z) :=
  ((UnaryFn.const 2).mul (orientationWireSegments_unary hZ)).mul
    (orientationWirePairs_unary hZ)

/-- The first occurrence edge follows the cyclic edge block. -/
theorem orientationWireIncidenceStart_unary {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    UnaryFn fun z => orientationWireIncidenceStart (Z z) :=
  (orientationWireCyclicStart_unary hZ).add (orientationWirePairs_unary hZ)

/-- The unused-variable edges follow the occurrence incidence block. -/
theorem orientationWireUnusedStart_unary {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    UnaryFn fun z => orientationWireUnusedStart (Z z) :=
  (orientationWireIncidenceStart_unary hZ).add
    ((UnaryFn.const 2).mul (orientationWireOccurrences_unary hZ))

/-- The total number of labelled graph edges is computable in unary polynomial time. -/
theorem orientationWireEdges_unary {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    UnaryFn fun z => orientationWireEdges (Z z) :=
  (orientationWireUnusedStart_unary hZ).add
    ((UnaryFn.const 2).mul (orientationWireUnused_unary hZ))

/-- Either endpoint of any natural edge index has a unary polynomial-time reader. -/
theorem orientationWireEndpoint_unary (right : Bool) {Z : List Bool → List Bool}
    {I : List Bool → ℕ} (hZ : Z ∈ FP) (hI : UnaryFn I) :
    UnaryFn fun z => orientationWireEndpoint right (Z z) (I z) := by
  have hcyclic := orientationWireCyclicStart_unary hZ
  have hincidence := orientationWireIncidenceStart_unary hZ
  have hunused := orientationWireUnusedStart_unary hZ
  have hspan := (UnaryFn.const 2).mul (orientationWireSegments_unary hZ)
  have hpath := orientationWirePathAddress_unary hZ (hI.div hspan)
    (((hI.mod hspan).div (UnaryFn.const 2)).add (UnaryFn.const right.toNat))
  have hp := hI.sub hcyclic
  have hcycle : UnaryFn fun z =>
      if right then orientationWirePairAddress (Z z)
        (orientationWireNextPair (Z z) (I z - orientationWireCyclicStart (Z z))) 1
      else orientationWirePairAddress (Z z) (I z - orientationWireCyclicStart (Z z)) 0 := by
    cases right
    · exact orientationWirePairAddress_unary hZ hp (UnaryFn.const 0)
    · exact orientationWirePairAddress_unary hZ (orientationWireNextPair_unary hZ hp)
        (UnaryFn.const 1)
  have hoffset := hI.sub hincidence
  have hocc := hoffset.div (UnaryFn.const 2)
  have hside := hoffset.mod (UnaryFn.const 2)
  have hsigned := UnaryFn.ite (orientationWireSign_fpPred hZ hocc)
    hside ((UnaryFn.const 1).sub hside)
  have hoccurrence : UnaryFn fun z =>
      if right then orientationWireConstraint
        (orientationWireClause (Z z) ((I z - orientationWireIncidenceStart (Z z)) / 2))
        (if orientationWireSign (Z z) ((I z - orientationWireIncidenceStart (Z z)) / 2)
          then (I z - orientationWireIncidenceStart (Z z)) % 2
          else 1 - (I z - orientationWireIncidenceStart (Z z)) % 2)
      else orientationWirePairAddress (Z z)
        (orientationWireOccPair (Z z) ((I z - orientationWireIncidenceStart (Z z)) / 2))
        ((I z - orientationWireIncidenceStart (Z z)) % 2) := by
    cases right
    · exact orientationWirePairAddress_unary hZ (orientationWireOccPair_unary hZ hocc) hside
    · exact orientationWireConstraint_unary (orientationWireClause_unary hZ hocc) hsigned
  have huoffset := hI.sub hunused
  have hui := huoffset.div (UnaryFn.const 2)
  have huside := huoffset.mod (UnaryFn.const 2)
  have htail : UnaryFn fun z =>
      if right then orientationWireUnusedAddress (Z z)
        ((I z - orientationWireUnusedStart (Z z)) / 2)
      else orientationWirePairAddress (Z z)
        (orientationWirePairOffset (Z z) (orientationWireUnusedVar (Z z)
          ((I z - orientationWireUnusedStart (Z z)) / 2)))
        ((I z - orientationWireUnusedStart (Z z)) % 2) := by
    cases right
    · exact orientationWirePairAddress_unary hZ
        (orientationWirePairOffset_unary hZ (orientationWireUnusedVar_unary hZ hui)) huside
    · exact orientationWireUnusedAddress_unary hZ hui
  exact UnaryFn.ite (FPPred.lt hI hcyclic) hpath
    (UnaryFn.ite (FPPred.lt hI hincidence) hcycle
      (UnaryFn.ite (FPPred.lt hI hunused) hoccurrence htail))

/-- The target indegree of any natural vertex address is a unary polynomial-time quantity. -/
theorem orientationWireTarget_unary {Z : List Bool → List Bool} {I : List Bool → ℕ}
    (hZ : Z ∈ FP) (hI : UnaryFn I) :
    UnaryFn fun z => orientationWireTarget (Z z) (I z) :=
  UnaryFn.ite (FPPred.lt hI ((UnaryFn.const 2).mul (orientationWireClauses_unary hZ)))
    (UnaryFn.ite (FPPred.eq (hI.mod (UnaryFn.const 2)) (UnaryFn.const 0))
      (UnaryFn.const 1)
      ((orientationWireClauseCount_unary hZ (hI.div (UnaryFn.const 2))).sub (UnaryFn.const 1)))
    (UnaryFn.ite (FPPred.lt hI (orientationWireUnusedAddress_unary hZ (UnaryFn.const 0)))
      (UnaryFn.const 2) (UnaryFn.const 1))

end Permanents
