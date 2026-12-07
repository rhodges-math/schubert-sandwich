import SchubertSandwich.DyadicEvaluation.Arithmetic.NatJetMultiplyFP

/-!
# Uniform finite matrix derivative product loops

A fixed-length dense state accumulates left multiplication by each encoded factor. The loop
is uniform in matrix dimension, derivative dimension, word width, and the number of factors.
Its finite-matrix meaning is the product of the factor stream in reverse order.
-/

namespace DyadicEvaluation

open RationalRotations

open Complexity LinearProgramming

/-- Accumulate left multiplication by a finite stream of natural-index matrix jets. -/
def natMatrixJetLoop {R : Type*} [Semiring R] (n : ℕ) (f : ℕ → NatMatrixJet R) (K : ℕ) :
    NatMatrixJet R :=
  loopN (fun i acc => natMatrixJetMul n (f i) acc) K (natMatrixJetOne n)

/-- A finite factor loop depends only on its factors below the loop length. -/
theorem natMatrixJetLoop_congr {R : Type*} [Semiring R] (n K : ℕ)
    {f g : ℕ → NatMatrixJet R} (h : ∀ i < K, f i = g i) :
    natMatrixJetLoop n f K = natMatrixJetLoop n g K := by
  induction K with
  | zero => rfl
  | succ K ih =>
    change natMatrixJetMul n (f K) (natMatrixJetLoop n f K) =
      natMatrixJetMul n (g K) (natMatrixJetLoop n g K)
    rw [h K (Nat.lt_succ_self K), ih (fun i hi => h i (by omega))]

/-- Left accumulation is the natural matrix jet product of the reversed finite factor stream. -/
theorem natMatrixJetLoop_reverse {R : Type*} [Semiring R] (n : ℕ)
    (f : ℕ → NatMatrixJet R) (K : ℕ) :
    natMatrixJetLoop n f K = natMatrixJetProduct n ((List.range K).reverse.map f) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    change natMatrixJetMul n (f K) (natMatrixJetLoop n f K) = _
    rw [ih]
    simp only [List.range_succ, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.map_cons, natMatrixJetProduct]

/-- The uniform word loop accumulating a finite stream of encoded matrix derivative factors. -/
def natJetProductStr (W n d K : ℕ) (factor : ℕ → List Bool) : List Bool :=
  loopN (fun i acc => natJetMulStr W n d (factor i) acc) K
    (natJetStr W n d (natMatrixJetOne n))

/-- Correct factor encodings make the word loop encode its exact integer derivative accumulator. -/
theorem natJetProductStr_eq (W n d K : ℕ) (factor : ℕ → List Bool) (f : ℕ → NatMatrixJet ℤ)
    (hf : ∀ i < K, factor i = natJetStr W n d (f i)) :
    natJetProductStr W n d K factor = natJetStr W n d (natMatrixJetLoop n f K) := by
  apply loopN_semiconj (natJetStr W n d)
  intro i hi
  rw [hf i hi, natJetMulStr_eq]

/-- The encoded identity matrix derivative state is polynomial-time in unary dimensions. -/
theorem natJetOneStr_mem_FP {W N D : List Bool → ℕ}
    (hW : UnaryFn W) (hN : UnaryFn N) (hD : UnaryFn D) :
    (fun z => natJetStr (W z) (N z) (D z) (natMatrixJetOne (N z))) ∈ FP := by
  have hN' := hN.comp pairFst_mem_FP
  have hW' := hW.comp pairFst_mem_FP
  have hq := UnaryFn.idx
  have hc := (hq.div hN').div hN'
  have hi := (hq.div hN').mod hN'
  have hj := hq.mod hN'
  have hdg := (FPPred.eq hi hj).and (FPPred.lt hi hN')
  have hval := WordFn.ite hdg (WordFn.const hW' 1) (WordFn.const hW' 0)
  have hentry := WordFn.ite (FPPred.eq hc (UnaryFn.const 0)) hval (WordFn.const hW' 0)
  apply vecStr_mem_FP (natJetStateLength_unary hN hD)
  apply hentry.of_eq
  intro q
  simp only [natJetEntry, natJetComponent, natMatrixJetOne]
  split_ifs <;> rfl


/-- Uniform finite matrix derivative product loops are polynomial-time. -/
theorem natJetProductStr_mem_FP {W N D K : List Bool → ℕ}
    {factor : List Bool → ℕ → List Bool} (hW : UnaryFn W) (hN : UnaryFn N)
    (hD : UnaryFn D) (hK : UnaryFn K)
    (hf : (fun y => factor (pairFst y) (pairSnd y).length) ∈ FP) :
    (fun z => natJetProductStr (W z) (N z) (D z) (K z) (factor z)) ∈ FP := by
  have hf' : (fun q => factor (pairFst (pairFst q)) (pairSnd q).length) ∈ FP := by
    simpa only [Function.comp_def, pairFst_pair, pairSnd_pair] using
      mem_FP_comp (mem_FP_pair ctx₂_mem_FP pairSnd_mem_FP) hf
  have hstate := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have hstep := natJetMulStr_mem_FP (hW.comp ctx₂_mem_FP) (hN.comp ctx₂_mem_FP)
    (hD.comp ctx₂_mem_FP) hf' hstate
  exact loopN_mem_FP hstep (natJetOneStr_mem_FP hW hN hD) hK
    ((natJetStateLength_unary hN hD).mul hW)
    (fun z i s _ => length_natJetMulStr (W z) (N z) (D z) (factor z i) s)
    (fun z => length_natJetStr _ _ _ _)

end DyadicEvaluation
