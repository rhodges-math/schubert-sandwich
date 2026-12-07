import SchubertSandwich.Encodings.BoundedSortingQuery
import Complexitylib.SAT.Encoding

/-! # Counts and occurrence fields of the SAT bitstream

Doubled data bits form the two equal pairs. The two unequal pairs end a literal or a clause.
All searches and counts are bounded by the encoded length, also on arbitrary bitstrings.
-/

namespace Permanents

open Complexity LinearProgramming

/-- Read the two bits of an aligned token. -/
def cnfTokenAt (code : List Bool) (i : ℕ) : Bool × Bool :=
  (code[2 * i]?.getD false, code[2 * i + 1]?.getD false)

/-- Count a specified token before a given token position. -/
def cnfPrefixTokenCount (token : Bool × Bool) (code : List Bool) (stop : ℕ) : ℕ :=
  ((Finset.range stop).filter fun i => cnfTokenAt code i = token).card

/-- Count all clause terminators in the aligned SAT stream. -/
def cnfClauseCount (code : List Bool) : ℕ :=
  cnfPrefixTokenCount (true, false) code (code.length / 2)

/-- Count all literal terminators in the aligned SAT stream. -/
def cnfLiteralCount (code : List Bool) : ℕ :=
  cnfPrefixTokenCount (false, true) code (code.length / 2)

/-- Find the terminator of a zero-based literal occurrence, or the length sentinel. -/
def cnfLiteralMarker (code : List Bool) (occurrence : ℕ) : ℕ :=
  firstIdx (fun i => cnfTokenAt code i = (false, true) ∧
    cnfPrefixTokenCount (false, true) code i = occurrence) (code.length / 2)

/-- Find the terminator of a zero-based clause, or the length sentinel. -/
def cnfClauseMarker (code : List Bool) (clause : ℕ) : ℕ :=
  firstIdx (fun i => cnfTokenAt code i = (true, false) ∧
    cnfPrefixTokenCount (true, false) code i = clause) (code.length / 2)

/-- The number of literal occurrences through the indicated clause. -/
def cnfClauseLiteralEnd (code : List Bool) (clause : ℕ) : ℕ :=
  cnfPrefixTokenCount (false, true) code (cnfClauseMarker code clause)

/-- Find the beginning of the doubled data before the selected literal terminator. -/
def cnfLiteralStart (code : List Bool) (occurrence : ℕ) : ℕ :=
  let stop := cnfLiteralMarker code occurrence
  firstIdx (fun i => ∀ j < stop, i ≤ j →
    ¬(cnfTokenAt code j = (false, true) ∨ cnfTokenAt code j = (true, false))) (stop + 1)

/-- Read the unary variable length after the sign bit of a literal. -/
def cnfLiteralVariable (code : List Bool) (occurrence : ℕ) : ℕ :=
  cnfLiteralMarker code occurrence - cnfLiteralStart code occurrence - 1

/-- Read the sign of the specified literal occurrence. -/
def cnfLiteralSign (code : List Bool) (occurrence : ℕ) : Bool :=
  (cnfTokenAt code (cnfLiteralStart code occurrence)).1

/-- Count the completed clauses before the specified literal terminator. -/
def cnfLiteralClause (code : List Bool) (occurrence : ℕ) : ℕ :=
  cnfPrefixTokenCount (true, false) code (cnfLiteralMarker code occurrence)

private theorem tokenBit_fpPred {Z : List Bool → List Bool} {I : List Bool → ℕ}
    (hZ : Z ∈ FP) (hI : UnaryFn I) (value : Bool) :
    FPPred (fun z => (Z z)[I z]?.getD false = value) := by
  cases value
  · apply (FPPred.getBit hZ hI).not.of_iff
    intro z
    exact Iff.of_eq (Bool.not_eq_true _)
  · exact FPPred.getBit hZ hI

private theorem cnfTokenAt_fpPred {Z : List Bool → List Bool} {I : List Bool → ℕ}
    (hZ : Z ∈ FP) (hI : UnaryFn I) (token : Bool × Bool) :
    FPPred (fun z => cnfTokenAt (Z z) (I z) = token) := by
  have hi := (UnaryFn.const 2).mul hI
  refine ((tokenBit_fpPred hZ hi token.1).and
    (tokenBit_fpPred hZ (hi.add (UnaryFn.const 1)) token.2)).of_iff ?_
  intro z
  cases token
  exact Iff.of_eq (Prod.mk.injEq _ _ _ _).symm

private theorem cnfPrefixTokenCount_unary (token : Bool × Bool)
    {Z : List Bool → List Bool} {T : List Bool → ℕ} (hZ : Z ∈ FP) (hT : UnaryFn T) :
    UnaryFn (fun z => cnfPrefixTokenCount token (Z z) (T z)) := by
  have ht := cnfTokenAt_fpPred (mem_FP_comp pairFst_mem_FP hZ) UnaryFn.index token
  refine (hT.count ht).of_eq fun z => ?_
  simp only [cnfPrefixTokenCount, Function.comp_apply, pairFst_pair, pairSnd_pair,
    List.length_replicate]

private theorem cnfTokenBound_unary {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    UnaryFn (fun z => (Z z).length / 2) :=
  (UnaryFn.length hZ).div (UnaryFn.const 2)

/-- Clause terminators are counted in unary polynomial time. -/
theorem cnfClauseCount_unary {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    UnaryFn (fun z => cnfClauseCount (Z z)) :=
  cnfPrefixTokenCount_unary (true, false) hZ (cnfTokenBound_unary hZ)

/-- Literal terminators are counted in unary polynomial time. -/
theorem cnfLiteralCount_unary {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    UnaryFn (fun z => cnfLiteralCount (Z z)) :=
  cnfPrefixTokenCount_unary (false, true) hZ (cnfTokenBound_unary hZ)

private theorem cnfClauseMarker_unary {Z : List Bool → List Bool} {I : List Bool → ℕ}
    (hZ : Z ∈ FP) (hI : UnaryFn I) :
    UnaryFn (fun z => cnfClauseMarker (Z z) (I z)) := by
  have hcode := mem_FP_comp pairFst_mem_FP hZ
  have htoken := cnfTokenAt_fpPred hcode UnaryFn.index (true, false)
  have hcount := cnfPrefixTokenCount_unary (true, false) hcode UnaryFn.index
  have htest := htoken.and (FPPred.eq hcount (hI.comp pairFst_mem_FP))
  apply UnaryFn.firstIdx_of_iff (cnfTokenBound_unary hZ) htest
  intro z j _
  simp only [Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate]

/-- The literal-prefix length through a clause is computable in unary polynomial time. -/
theorem cnfClauseLiteralEnd_unary {Z : List Bool → List Bool} {I : List Bool → ℕ}
    (hZ : Z ∈ FP) (hI : UnaryFn I) :
    UnaryFn (fun z => cnfClauseLiteralEnd (Z z) (I z)) :=
  cnfPrefixTokenCount_unary (false, true) hZ (cnfClauseMarker_unary hZ hI)

private theorem cnfLiteralMarker_unary {Z : List Bool → List Bool} {O : List Bool → ℕ}
    (hZ : Z ∈ FP) (hO : UnaryFn O) :
    UnaryFn (fun z => cnfLiteralMarker (Z z) (O z)) := by
  have hcode := mem_FP_comp pairFst_mem_FP hZ
  have htoken := cnfTokenAt_fpPred hcode UnaryFn.index (false, true)
  have hcount := cnfPrefixTokenCount_unary (false, true) hcode UnaryFn.index
  have htest := htoken.and (FPPred.eq hcount (hO.comp pairFst_mem_FP))
  apply UnaryFn.firstIdx_of_iff (cnfTokenBound_unary hZ) htest
  intro z j _
  simp only [Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate]

private theorem cnfLiteralStart_unary {Z : List Bool → List Bool} {O : List Bool → ℕ}
    (hZ : Z ∈ FP) (hO : UnaryFn O) :
    UnaryFn (fun z => cnfLiteralStart (Z z) (O z)) := by
  classical
  have hstop := cnfLiteralMarker_unary hZ hO
  have hcode := mem_FP_comp pairFst_mem_FP (mem_FP_comp pairFst_mem_FP hZ)
  have hdata := ((cnfTokenAt_fpPred hcode UnaryFn.index (false, true)).or
    (cnfTokenAt_fpPred hcode UnaryFn.index (true, false))).not
  have hi := FPPred.le (UnaryFn.index.comp pairFst_mem_FP) UnaryFn.index
  have hall := FPPred.forall_lt (hstop.comp pairFst_mem_FP) (hi.not.or hdata)
  apply UnaryFn.firstIdx_of_iff (hstop.add (UnaryFn.const 1)) hall
  intro z j _
  simp only [Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate, not_or]
  constructor
  · intro h i hi hji
    exact (h i hi).resolve_left (not_not_intro hji)
  · intro h i hi
    by_cases hji : j ≤ i
    · exact Or.inr (h i hi hji)
    · exact Or.inl hji

/-- Literal variable indices are readable in unary polynomial time. -/
theorem cnfLiteralVariable_unary {Z : List Bool → List Bool} {O : List Bool → ℕ}
    (hZ : Z ∈ FP) (hO : UnaryFn O) :
    UnaryFn (fun z => cnfLiteralVariable (Z z) (O z)) :=
  ((cnfLiteralMarker_unary hZ hO).sub (cnfLiteralStart_unary hZ hO)).sub (UnaryFn.const 1)

/-- Literal polarities are readable as one-bit polynomial-time outputs. -/
theorem cnfLiteralSign_mem_FP {Z : List Bool → List Bool} {O : List Bool → ℕ}
    (hZ : Z ∈ FP) (hO : UnaryFn O) :
    (fun z => [cnfLiteralSign (Z z) (O z)]) ∈ FP :=
  getBit_mem_FP hZ ((UnaryFn.const 2).mul (cnfLiteralStart_unary hZ hO))

/-- Literal clause indices are readable in unary polynomial time. -/
theorem cnfLiteralClause_unary {Z : List Bool → List Bool} {O : List Bool → ℕ}
    (hZ : Z ∈ FP) (hO : UnaryFn O) :
    UnaryFn (fun z => cnfLiteralClause (Z z) (O z)) :=
  cnfPrefixTokenCount_unary (true, false) hZ (cnfLiteralMarker_unary hZ hO)

end Permanents
