import SchubertSandwich.Paper.InputWordData

/-! # Computing a product from the middle permutation's descents

The candidate simple reflections are read in increasing cut order. Once the cuts
are separated, recomposition can be checked by reading the neighbors of each position.
-/

noncomputable section

namespace Sandwich

open Complexity Encodings
open scoped Classical

/-- A bounded entry of the middle permutation in the internal input. -/
def secondPermutationEntry (z : List Bool) (i : ℕ) : ℕ :=
  boundedTripleEntry (inputDimension z) 1 i z

/-- The middle entry can be read effectively in unary. -/
theorem secondPermutationEntry_unary {Z : List Bool → List Bool} {I : List Bool → ℕ}
    (hZ : Z ∈ FP) (hI : UnaryFn I) : UnaryFn (fun z => secondPermutationEntry (Z z) (I z)) :=
  boundedTripleEntry_unary hZ (inputDimension_unary hZ) (UnaryFn.const 1) hI

/-- An adjacent descent at the indicated cut, when the cut is in range. -/
def pathCutDescent (z : List Bool) (cut : ℕ) : Prop :=
  secondPermutationEntry z (cut + 1) < secondPermutationEntry z cut

/-- Testing whether an in-range cut is a descent is polynomial-time. -/
theorem pathCutDescent_fpPred {Z : List Bool → List Bool} {K : List Bool → ℕ}
    (hZ : Z ∈ FP) (hK : UnaryFn K) : FPPred (fun x => pathCutDescent (Z x) (K x)) :=
  FPPred.lt (secondPermutationEntry_unary hZ (hK.add (UnaryFn.const 1)))
    (secondPermutationEntry_unary hZ hK)

/-- A descent can be used only at a position with a right neighbor. -/
def activeDescentCut (z : List Bool) (i : ℕ) : Prop :=
  i < inputDimension z - 1 ∧ pathCutDescent z i

/-- A positive position is the right member of the preceding active cut. -/
def precedingDescentCut (z : List Bool) (i : ℕ) : Prop :=
  0 < i ∧ activeDescentCut z (i - 1)

private theorem activeDescentCut_fpPred {Z : List Bool → List Bool} {I : List Bool → ℕ}
    (hZ : Z ∈ FP) (hI : UnaryFn I) : FPPred (fun x => activeDescentCut (Z x) (I x)) :=
  (FPPred.lt hI ((inputDimension_unary hZ).sub (UnaryFn.const 1))).and
    (pathCutDescent_fpPred hZ hI)

private theorem precedingDescentCut_fpPred {Z : List Bool → List Bool} {I : List Bool → ℕ}
    (hZ : Z ∈ FP) (hI : UnaryFn I) : FPPred (fun x => precedingDescentCut (Z x) (I x)) :=
  (FPPred.lt (UnaryFn.const 0) hI).and (activeDescentCut_fpPred hZ (hI.sub (UnaryFn.const 1)))

/-- The position image in the simple product if its selected cuts are separated. -/
def descentProductEntry (z : List Bool) (i : ℕ) : ℕ :=
  if activeDescentCut z i then i + 1
  else if precedingDescentCut z i then i - 1 else i

private theorem descentProductEntry_unary {Z : List Bool → List Bool} {I : List Bool → ℕ}
    (hZ : Z ∈ FP) (hI : UnaryFn I) : UnaryFn (fun x => descentProductEntry (Z x) (I x)) :=
  UnaryFn.ite (activeDescentCut_fpPred hZ hI) (hI.add (UnaryFn.const 1))
    (UnaryFn.ite (precedingDescentCut_fpPred hZ hI) (hI.sub (UnaryFn.const 1)) hI)

/-- Adjacent descents are forbidden, and their product must reproduce every middle entry. -/
def descentProductCheck (z : List Bool) : Prop :=
  (∀ i < inputDimension z - 1, activeDescentCut z i → ¬activeDescentCut z (i + 1)) ∧
  ∀ i < inputDimension z, secondPermutationEntry z i = descentProductEntry z i

/-- Checking separation and recomposing the simple product takes deterministic polynomial time. -/
theorem descentProductCheck_fpPred : FPPred descentProductCheck := by
  have hn := inputDimension_unary id_mem_FP
  have hfirst := activeDescentCut_fpPred pairFst_mem_FP UnaryFn.index
  have hnext := activeDescentCut_fpPred pairFst_mem_FP (UnaryFn.index.add (UnaryFn.const 1))
  have hsep := FPPred.forall_lt (hn.sub (UnaryFn.const 1)) (hfirst.not.or hnext.not)
  have hentry := secondPermutationEntry_unary pairFst_mem_FP UnaryFn.index
  have hreconstruct := descentProductEntry_unary pairFst_mem_FP UnaryFn.index
  have hprod := FPPred.forall_lt hn (FPPred.eq hentry hreconstruct)
  refine (hsep.and hprod).of_iff fun z => ?_
  simp only [descentProductCheck, id_eq, pairFst_pair, pairSnd_pair, List.length_replicate,
    ← imp_iff_not_or]

end Sandwich
