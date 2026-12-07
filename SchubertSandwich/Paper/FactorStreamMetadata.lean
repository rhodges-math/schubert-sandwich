import SchubertSandwich.Paper.PermutationInputEvaluation

/-!
# Factor stream metadata derived from the three input lists

Left accumulation reads the adjointed second or third word forwards, the independent phases,
and the first word backwards. Source positions follow the canonical radii/angles/phases
block order. All metadata functions are total polynomial-time unary computations.
-/

noncomputable section

namespace Sandwich

open Encodings Complexity LinearProgramming

/-- The common permutation dimension read from the first input list. -/
def inputDimension (z : List Bool) : ℕ := tripleListLength 0 z

/-- Natural row lookup for the fixed permutation frame on the left of both target products. -/
def inputRhoRow (z : List Bool) (i : ℕ) : ℕ :=
  inputDimension z - 1 - boundedTripleEntry (inputDimension z) 0 i z

/-- The three canonical word lengths, with value reversal on the first two lists. -/
def inputWordLength (word : Fin 3) (z : List Bool) : ℕ :=
  boundedTripleInversionCount (decide (word.val < 2)) (inputDimension z) word.val z

/-- A canonical word label derived internally from its input permutation list. -/
def inputWordLabel (word : Fin 3) (q : ℕ) (z : List Bool) : ℕ :=
  boundedSortingQuery (decide (word.val < 2)) (inputDimension z) word.val q z

/-- Total rotation occurrences across the three canonical words. -/
def inputOccurrenceCount (z : List Bool) : ℕ :=
  inputWordLength 0 z + (inputWordLength 1 z + inputWordLength 2 z)

/-- Select the second or third word for the corresponding target matrix. -/
def tailWord (third : Bool) : Fin 3 := if third then 2 else 1

/-- The occurrence offset of the adjointed tail word. -/
def tailOccurrenceOffset (third : Bool) (z : List Bool) : ℕ :=
  if third then inputWordLength 0 z + inputWordLength 1 z else inputWordLength 0 z

/-- Number of factors in the variable part of one target matrix. -/
def factorStreamLength (third : Bool) (z : List Bool) : ℕ :=
  inputWordLength (tailWord third) z + inputDimension z + inputWordLength 0 z

/-- The first-word query used by a left-accumulated stream suffix. -/
def firstWordQuery (third : Bool) (z : List Bool) (k : ℕ) : ℕ :=
  inputWordLength 0 z - 1 - (k - (inputWordLength (tailWord third) z + inputDimension z))

/-- A stream factor is a diagonal phase exactly on the middle block of positions. -/
def streamIsPhase (third : Bool) (z : List Bool) (k : ℕ) : Bool :=
  decide (inputWordLength (tailWord third) z ≤ k ∧
    k < inputWordLength (tailWord third) z + inputDimension z)

/-- Exactly the initial tail-word factors are adjointed. -/
def streamIsAdjoint (third : Bool) (z : List Bool) (k : ℕ) : Bool :=
  decide (k < inputWordLength (tailWord third) z)

/-- The selected adjacent block label or diagonal phase coordinate. -/
def streamActive (third : Bool) (z : List Bool) (k : ℕ) : ℕ :=
  if k < inputWordLength (tailWord third) z then inputWordLabel (tailWord third) k z
  else if k < inputWordLength (tailWord third) z + inputDimension z then
    k - inputWordLength (tailWord third) z
  else inputWordLabel 0 (firstWordQuery third z k) z

/-- The global radius coordinate of a factor, with zero as the unused phase radius. -/
def streamRadial (third : Bool) (z : List Bool) (k : ℕ) : ℕ :=
  if k < inputWordLength (tailWord third) z then tailOccurrenceOffset third z + k
  else if k < inputWordLength (tailWord third) z + inputDimension z then 0
  else firstWordQuery third z k

/-- The global rotation-angle or terminal-phase source coordinate. -/
def streamAngular (third : Bool) (z : List Bool) (k : ℕ) : ℕ :=
  if k < inputWordLength (tailWord third) z then
    inputOccurrenceCount z + (tailOccurrenceOffset third z + k)
  else if k < inputWordLength (tailWord third) z + inputDimension z then
    2 * inputOccurrenceCount z + (if third then inputDimension z else 0) +
      (k - inputWordLength (tailWord third) z)
  else inputOccurrenceCount z + firstWordQuery third z k

/-- The input permutation dimension is polynomial-time in unary. -/
theorem inputDimension_unary {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    UnaryFn fun z => inputDimension (Z z) := tripleListLength_unary hZ (UnaryFn.const 0)

/-- The fixed frame row is computed in polynomial time without an inverse permutation lookup. -/
theorem inputRhoRow_unary {Z : List Bool → List Bool} {I : List Bool → ℕ}
    (hZ : Z ∈ FP) (hI : UnaryFn I) : UnaryFn fun z => inputRhoRow (Z z) (I z) :=
  ((inputDimension_unary hZ).sub (UnaryFn.const 1)).sub
    (boundedTripleEntry_unary hZ (inputDimension_unary hZ) (UnaryFn.const 0) hI)


/-- Each canonical word length is polynomial-time from the corresponding list. -/
theorem inputWordLength_unary (word : Fin 3) {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    UnaryFn fun z => inputWordLength word (Z z) :=
  boundedTripleInversionCount_unary _ hZ (inputDimension_unary hZ) (UnaryFn.const word.val)

/-- Each queried canonical word label is polynomial-time from the three lists. -/
theorem inputWordLabel_unary (word : Fin 3) {Z : List Bool → List Bool} {Q : List Bool → ℕ}
    (hZ : Z ∈ FP) (hQ : UnaryFn Q) : UnaryFn fun z => inputWordLabel word (Q z) (Z z) :=
  boundedSortingQuery_unary _ hZ (inputDimension_unary hZ) (UnaryFn.const word.val) hQ

/-- The total occurrence count is polynomial-time in unary. -/
theorem inputOccurrenceCount_unary {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    UnaryFn fun z => inputOccurrenceCount (Z z) :=
  (inputWordLength_unary 0 hZ).add ((inputWordLength_unary 1 hZ).add (inputWordLength_unary 2 hZ))

/-- The tail-word occurrence offset is polynomial-time. -/
theorem tailOccurrenceOffset_unary (third : Bool) {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    UnaryFn fun z => tailOccurrenceOffset third (Z z) := by
  have hflag : FPPred fun _ : List Bool => third = true :=
    ⟨fun _ => third, constFn_mem_FP [third], fun _ => Iff.rfl⟩
  exact UnaryFn.ite hflag
    ((inputWordLength_unary 0 hZ).add (inputWordLength_unary 1 hZ)) (inputWordLength_unary 0 hZ)

/-- The factor stream length is polynomial-time. -/
theorem factorStreamLength_unary (third : Bool) {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    UnaryFn fun z => factorStreamLength third (Z z) :=
  ((inputWordLength_unary (tailWord third) hZ).add (inputDimension_unary hZ)).add
    (inputWordLength_unary 0 hZ)

/-- The reversed first-word query is polynomial-time on an indexed input context. -/
theorem firstWordQuery_unary (third : Bool) {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    UnaryFn fun y => firstWordQuery third (Z (pairFst y)) (pairSnd y).length :=
  ((inputWordLength_unary 0 (mem_FP_comp pairFst_mem_FP hZ)).sub (UnaryFn.const 1)).sub
    (UnaryFn.idx.sub ((inputWordLength_unary (tailWord third)
      (mem_FP_comp pairFst_mem_FP hZ)).add (inputDimension_unary (mem_FP_comp pairFst_mem_FP hZ))))

/-- The terminal-phase kind flag of a factor is polynomial-time. -/
theorem streamIsPhase_fpPred (third : Bool) {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    FPPred fun y => streamIsPhase third (Z (pairFst y)) (pairSnd y).length = true := by
  have hn := inputDimension_unary (mem_FP_comp pairFst_mem_FP hZ)
  have ht := inputWordLength_unary (tailWord third) (mem_FP_comp pairFst_mem_FP hZ)
  exact ((FPPred.le ht UnaryFn.idx).and (FPPred.lt UnaryFn.idx (ht.add hn))).of_iff
    (fun _ => decide_eq_true_iff.symm)

/-- The adjoint kind flag of a factor is polynomial-time. -/
theorem streamIsAdjoint_fpPred (third : Bool) {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    FPPred fun y => streamIsAdjoint third (Z (pairFst y)) (pairSnd y).length = true := by
  have ht := inputWordLength_unary (tailWord third) (mem_FP_comp pairFst_mem_FP hZ)
  exact (FPPred.lt UnaryFn.idx ht).of_iff
    (fun _ => decide_eq_true_iff.symm)

/-- Adjacent labels and diagonal active coordinates are polynomial-time factor metadata. -/
theorem streamActive_unary (third : Bool) {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    UnaryFn fun y => streamActive third (Z (pairFst y)) (pairSnd y).length := by
  have hctx := mem_FP_comp pairFst_mem_FP hZ
  have ht := inputWordLength_unary (tailWord third) hctx
  have hn := inputDimension_unary hctx
  exact UnaryFn.ite (FPPred.lt UnaryFn.idx ht)
    (inputWordLabel_unary (tailWord third) hctx UnaryFn.idx)
    (UnaryFn.ite (FPPred.lt UnaryFn.idx (ht.add hn)) (UnaryFn.idx.sub ht)
      (inputWordLabel_unary 0 hctx (firstWordQuery_unary third hZ)))

/-- Global radius positions are polynomial-time factor metadata. -/
theorem streamRadial_unary (third : Bool) {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    UnaryFn fun y => streamRadial third (Z (pairFst y)) (pairSnd y).length := by
  have hctx := mem_FP_comp pairFst_mem_FP hZ
  have ht := inputWordLength_unary (tailWord third) hctx
  have hn := inputDimension_unary hctx
  exact UnaryFn.ite (FPPred.lt UnaryFn.idx ht)
    ((tailOccurrenceOffset_unary third hctx).add UnaryFn.idx)
    (UnaryFn.ite (FPPred.lt UnaryFn.idx (ht.add hn)) (UnaryFn.const 0)
      (firstWordQuery_unary third hZ))

/-- Global rotation-angle and terminal-phase positions are polynomial-time factor metadata. -/
theorem streamAngular_unary (third : Bool) {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    UnaryFn fun y => streamAngular third (Z (pairFst y)) (pairSnd y).length := by
  have hctx := mem_FP_comp pairFst_mem_FP hZ
  have ht := inputWordLength_unary (tailWord third) hctx
  have hn := inputDimension_unary hctx
  have hs := inputOccurrenceCount_unary hctx
  have hoffset : UnaryFn fun y => if third then inputDimension (Z (pairFst y)) else 0 := by
    cases third
    · exact UnaryFn.const 0
    · exact hn
  exact UnaryFn.ite (FPPred.lt UnaryFn.idx ht)
    (hs.add ((tailOccurrenceOffset_unary third hctx).add UnaryFn.idx))
    (UnaryFn.ite (FPPred.lt UnaryFn.idx (ht.add hn))
      ((((UnaryFn.const 2).mul hs).add hoffset).add (UnaryFn.idx.sub ht))
      (hs.add (firstWordQuery_unary third hZ)))

end Sandwich
