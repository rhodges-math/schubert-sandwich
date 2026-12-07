import SchubertSandwich.Paper.Parameters
import SchubertSandwich.Paper.ParameterFP
import SchubertSandwich.Paper.SchubertInput
import SchubertSandwich.Encodings.UnaryEncoding
import SchubertSandwich.Encodings.PermutationCodeFP
import SchubertSandwich.RelativizedClasses.SeedPadding

/-!
# The canonical raw verifier wire

An input pairs the rank-prefixed positive integer stream with unary accuracy. A verifier
context pairs that input with its seed/witness pair. Valid triples are translated to the
internal permutation encoding of the evaluator.
-/

noncomputable section

namespace Sandwich

open Complexity LinearProgramming Encodings RelativizedClasses

/-- The rank-prefixed code for three zero-based permutation lists, paired with unary accuracy. -/
def inputCode (u v w : List ℕ) (s : ℕ) : List Bool :=
  pair (permutationCode u.length (u.map Nat.succ) (v.map Nat.succ) (w.map Nat.succ)) (unaryList s)

/-- The prescribed verifier context: input paired with seed and witness. -/
def verifierCode (y seed witness : List Bool) : List Bool := pair y (pair seed witness)

/-- The internally translated triple of a raw input. -/
def inputTriple (y : List Bool) : List Bool := paperTripleToInternal (pairFst y)

/-- Requested accuracy is read in unary. -/
def inputAccuracy (y : List Bool) : ℕ := (pairSnd y).length

/-- Permutation rank is the number of entries in the first list. -/
def inputRank (y : List Bool) : ℕ := inputDimension (inputTriple y)

/-- The input part of a raw verifier context. -/
def verifierData (z : List Bool) : List Bool := pairFst z

/-- The seed part of a raw verifier context. -/
def verifierSeed (z : List Bool) : List Bool := pairFst (pairSnd z)

/-- The witness part of a raw verifier context. -/
def verifierWitness (z : List Bool) : List Bool := pairSnd (pairSnd z)

/-- Canonical paired input and unary accuracy syntax. -/
def CanonicalCode (y : List Bool) : Prop :=
  y = pair (pairFst y) (unaryList (inputAccuracy y))

/-- Canonical outer and seed/witness pairing syntax. -/
def CanonicalVerifier (z : List Bool) : Prop :=
  z = verifierCode (verifierData z) (verifierSeed z) (verifierWitness z)

/-- A well-formed positive-rank permutation input, before checking degree compatibility. -/
def ValidCode (y : List Bool) : Prop :=
  CanonicalCode y ∧ ValidPermutationTriple (inputTriple y) ∧ 1 ≤ inputRank y

/-- A well-formed input satisfying the paper's degree condition. -/
def BalancedCode (y : List Bool) : Prop := ValidCode y ∧ inputIsBalanced (inputTriple y)

/-- The rank-at-least-two branch that uses the cube verifiers. -/
def NontrivialCode (y : List Bool) : Prop := BalancedCode y ∧ 2 ≤ inputRank y

/-- The exact seed length is zero on the rank-one and rejection branches. -/
def rawSeedLength (y : List Bool) : ℕ := by
  classical
  exact if NontrivialCode y then seedLength (inputRank y) (inputAccuracy y) else 0

/-- The exact common witness length is one on the rank-one and rejection branches. -/
def rawWitnessLength (y : List Bool) : ℕ := by
  classical
  exact if NontrivialCode y then witnessLength (inputRank y) (inputAccuracy y) else 1

/-- The main branch uses the exact geometric seed length. -/
theorem rawSeedLength_of_nontrivial {y : List Bool} (hy : NontrivialCode y) :
    rawSeedLength y = seedLength (inputRank y) (inputAccuracy y) := by
  unfold rawSeedLength
  exact ite_eq_left hy

/-- The main branch uses the exact geometric witness length. -/
theorem rawWitnessLength_of_nontrivial {y : List Bool} (hy : NontrivialCode y) :
    rawWitnessLength y = witnessLength (inputRank y) (inputAccuracy y) := by
  unfold rawWitnessLength
  exact ite_eq_left hy

/-- Rank one, malformed inputs and unbalanced inputs have the prescribed short fields. -/
theorem rawLengths_of_not_nontrivial {y : List Bool} (hy : ¬ NontrivialCode y) :
    rawSeedLength y = 0 ∧ rawWitnessLength y = 1 := by
  unfold rawSeedLength rawWitnessLength
  exact ⟨ite_eq_right hy, ite_eq_right hy⟩

/-- Pairing an external code with unary accuracy translates exactly that external code. -/
@[simp] theorem inputTriple_accuracyPair (x : List Bool) (s : ℕ) :
    inputTriple (accuracyPair x s) = paperTripleToInternal x := by
  simp only [inputTriple, accuracyPair, pairFst_pair]

/-- The verifier reads the requested unary accuracy. -/
@[simp] theorem inputAccuracy_accuracyPair (x : List Bool) (s : ℕ) :
    inputAccuracy (accuracyPair x s) = s := by
  simp only [inputAccuracy, accuracyPair, pairSnd_pair, List.length_replicate]

/-- A canonical accuracy pair is valid exactly when its external triple is valid. -/
theorem validCode_accuracyPair_iff (x : List Bool) (s : ℕ) :
    ValidCode (accuracyPair x s) ↔ PaperTripleValid x := by
  constructor
  · intro h
    by_contra hp
    have hcanonical := h.2.1
    rw [inputTriple_accuracyPair, paperTripleToInternal_of_invalid hp] at hcanonical
    exact not_validPermutationTriple_nil hcanonical
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · unfold CanonicalCode
      rw [inputAccuracy_accuracyPair]
      simp only [accuracyPair, pairFst_pair, unaryList]
    · rw [inputTriple_accuracyPair]
      exact validPermutationTriple_translation h
    · rw [inputRank, inputTriple_accuracyPair, inputDimension_translation h]
      exact paperRank_pos h

/-- Raw seed and witness fields have exactly the prescribed lengths. -/
def ValidVerifier (z : List Bool) : Prop :=
  CanonicalVerifier z ∧ (verifierSeed z).length = rawSeedLength (verifierData z) ∧
    (verifierWitness z).length = rawWitnessLength (verifierData z)

/-- Reading a canonical code runs the bounded translation on its permutation stream. -/
@[simp] theorem inputTriple_inputCode (u v w : List ℕ) (s : ℕ) :
    inputTriple (inputCode u v w s) =
      paperTripleToInternal
        (permutationCode u.length (u.map Nat.succ) (v.map Nat.succ) (w.map Nat.succ)) := by
  simp only [inputTriple, inputCode, pairFst_pair]

/-- Reading unary accuracy from the canonical input code. -/
@[simp] theorem inputAccuracy_inputCode (u v w : List ℕ) (s : ℕ) :
    inputAccuracy (inputCode u v w s) = s := by
  simp only [inputAccuracy, inputCode, pairSnd_pair, unaryList, List.length_replicate]

/-- Read the input from its canonical verifier context. -/
@[simp] theorem verifierInput_verifierCode (y seed witness : List Bool) :
    verifierData (verifierCode y seed witness) = y := by
  simp only [verifierData, verifierCode, pairFst_pair]

/-- Read the seed from its canonical verifier context. -/
@[simp] theorem verifierSeed_verifierCode (y seed witness : List Bool) :
    verifierSeed (verifierCode y seed witness) = seed := by
  simp only [verifierSeed, verifierCode, pairSnd_pair, pairFst_pair]

/-- Read the witness from its canonical verifier context. -/
@[simp] theorem verifierWitness_verifierCode (y seed witness : List Bool) :
    verifierWitness (verifierCode y seed witness) = witness := by
  simp only [verifierWitness, verifierCode, pairSnd_pair]

/-- The canonical verifier wire is valid whenever its two fields have the prescribed lengths. -/
theorem validVerifier_code (y seed witness : List Bool)
    (hseed : seed.length = rawSeedLength y)
    (hwitness : witness.length = rawWitnessLength y) :
    ValidVerifier (verifierCode y seed witness) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [CanonicalVerifier, verifierInput_verifierCode,
      verifierSeed_verifierCode, verifierWitness_verifierCode]
  · simpa only [verifierSeed_verifierCode, verifierInput_verifierCode] using hseed
  · simpa only [verifierWitness_verifierCode, verifierInput_verifierCode] using hwitness

/-- The input and both auxiliary strings are polynomial-time projections. -/
theorem verifierInput_mem_FP : verifierData ∈ FP := pairFst_mem_FP

/-- The raw seed projection is polynomial-time. -/
theorem verifierSeed_mem_FP : verifierSeed ∈ FP := mem_FP_comp pairSnd_mem_FP pairFst_mem_FP

/-- The raw witness projection is polynomial-time. -/
theorem verifierWitness_mem_FP : verifierWitness ∈ FP := mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP

/-- Reading and translating the triple component is polynomial-time. -/
theorem inputTriple_mem_FP : inputTriple ∈ FP :=
  mem_FP_comp pairFst_mem_FP paperTripleToInternal_mem_FP

/-- Unary requested accuracy is polynomial-time. -/
theorem inputAccuracy_unary : UnaryFn inputAccuracy := UnaryFn.length pairSnd_mem_FP

/-- The parsed rank is polynomial-time in unary. -/
theorem inputRank_unary : UnaryFn inputRank := inputDimension_unary inputTriple_mem_FP

/-- Canonical input/unary syntax is a polynomial-time test. -/
theorem canonicalCode_fpPred : FPPred CanonicalCode :=
  FPPred.eqString id_mem_FP (mem_FP_pair pairFst_mem_FP
    (inputAccuracy_unary.replicate_mem_FP true))

/-- Both layers of verifier pairing are checked in polynomial time. -/
theorem canonicalVerifier_fpPred : FPPred CanonicalVerifier :=
  FPPred.eqString id_mem_FP (mem_FP_pair verifierInput_mem_FP
    (mem_FP_pair verifierSeed_mem_FP verifierWitness_mem_FP))

/-- The malformed-input test, including rank zero, is polynomial-time. -/
theorem validCode_fpPred : FPPred ValidCode :=
  canonicalCode_fpPred.and ((validPermutationTriple_fpPred.comp inputTriple_mem_FP).and
    (FPPred.le (UnaryFn.const 1) inputRank_unary))

/-- Degree compatibility is checked in polynomial time. -/
theorem balancedCode_fpPred : FPPred BalancedCode :=
  validCode_fpPred.and (inputIsBalanced_fpPred.comp inputTriple_mem_FP)

/-- The branch choosing both geometric lengths is a polynomial-time predicate. -/
theorem nontrivialCode_fpPred : FPPred NontrivialCode :=
  balancedCode_fpPred.and (FPPred.le (UnaryFn.const 2) inputRank_unary)

/-- The public exact seed-length function is polynomial-time in unary. -/
theorem rawSeedLength_unary : UnaryFn rawSeedLength := by
  classical
  exact UnaryFn.ite nontrivialCode_fpPred (seedLength_unary inputRank_unary inputAccuracy_unary)
    (UnaryFn.const 0)

/-- The public exact common witness-length function is polynomial-time in unary. -/
theorem rawWitnessLength_unary : UnaryFn rawWitnessLength := by
  classical
  exact UnaryFn.ite nontrivialCode_fpPred
    (witnessLength_unary inputRank_unary inputAccuracy_unary) (UnaryFn.const 1)

/-- Raw verifier syntax and both exact field-length checks are polynomial-time. -/
theorem validVerifier_fpPred : FPPred ValidVerifier :=
  canonicalVerifier_fpPred.and
    ((FPPred.eq (UnaryFn.length verifierSeed_mem_FP)
      (rawSeedLength_unary.comp verifierInput_mem_FP)).and
      (FPPred.eq (UnaryFn.length verifierWitness_mem_FP)
        (rawWitnessLength_unary.comp verifierInput_mem_FP)))

/-- The canonical full witness accepted by the rank-one branch. -/
def CanonicalWitness (z : List Bool) : Prop :=
  verifierWitness z = List.replicate (rawWitnessLength (verifierData z)) false

/-- The rank-one singleton witness is checked in polynomial time. -/
theorem canonicalWitness_fpPred : FPPred CanonicalWitness :=
  FPPred.eqString verifierWitness_mem_FP
    ((rawWitnessLength_unary.comp verifierInput_mem_FP).replicate_mem_FP false)

end Sandwich
