import SchubertSandwich.Encodings.FixedPermutations
import SchubertSandwich.RelativizedClasses.SeedPadding

/-! # Rank-uniform discrepancy decoder inputs

The parameter header contains only the rank and unary accuracy. The description
itself contains all three permutations, so one decoder covers every triple of that rank.
-/

namespace Sandwich

open Complexity Encodings RelativizedClasses

/-- Pair unary rank and accuracy parameters with the fixed-width discrepancy description. -/
def descriptionCode (rank accuracy : ℕ) (description : List Bool) : List Bool :=
  pair (pair (List.replicate rank true) (List.replicate accuracy true)) description

/-- The declared rank in the uniform decoder's parameter header. -/
def decoderRank (code : List Bool) : ℕ := (pairFst (pairFst code)).length

/-- The declared unary accuracy in the uniform decoder's parameter header. -/
def decoderAccuracy (code : List Bool) : ℕ := (pairSnd (pairFst code)).length

/-- The external Schubert triple read from the description's permutation fields. -/
def compressionTriple (code : List Bool) : List Bool :=
  fixedPermutationCode (decoderRank code) (pairSnd code)

/-- The triple and accuracy recomputed from a complete uniform decoder input. -/
def compressionData (code : List Bool) : List Bool :=
  accuracyPair (compressionTriple code) (decoderAccuracy code)

/-- The parameter header recovers the declared rank exactly. -/
@[simp] theorem decoderRank_descriptionCode (rank accuracy : ℕ) (description : List Bool) :
    decoderRank (descriptionCode rank accuracy description) = rank := by
  simp only [decoderRank, descriptionCode, pairFst_pair, List.length_replicate]

/-- The parameter header recovers the declared accuracy exactly. -/
@[simp] theorem decoderAccuracy_descriptionCode (rank accuracy : ℕ) (description : List Bool) :
    decoderAccuracy (descriptionCode rank accuracy description) = accuracy := by
  simp only [decoderAccuracy, descriptionCode, pairFst_pair, pairSnd_pair, List.length_replicate]

/-- The declared rank is a polynomial-time unary parameter. -/
theorem decoderRank_unary : UnaryFn decoderRank :=
  UnaryFn.length (mem_FP_comp pairFst_mem_FP pairFst_mem_FP)

/-- The declared accuracy is a polynomial-time unary parameter. -/
theorem decoderAccuracy_unary : UnaryFn decoderAccuracy :=
  UnaryFn.length (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP)

/-- The fixed permutation fields are converted to a Schubert input in polynomial time. -/
theorem compressionTriple_mem_FP : compressionTriple ∈ FP :=
  fixedPermutationCode_mem_FP decoderRank_unary pairSnd_mem_FP

/-- Reconstructing the triple and its accuracy is a uniform polynomial-time operation. -/
theorem compressionData_mem_FP : compressionData ∈ FP :=
  mem_FP_pair compressionTriple_mem_FP (decoderAccuracy_unary.replicate_mem_FP true)

/-- Writing a uniform decoder context is polynomial-time in its unary parameter sizes. -/
theorem descriptionCode_mem_FP {N S : List Bool → ℕ} {D : List Bool → List Bool}
    (hN : UnaryFn N) (hS : UnaryFn S) (hD : D ∈ FP) :
    (fun z => descriptionCode (N z) (S z) (D z)) ∈ FP :=
  mem_FP_pair (mem_FP_pair (hN.replicate_mem_FP true) (hS.replicate_mem_FP true)) hD

/-- A typed permutation prefix is decoded independently of the rest of its description. -/
theorem compressionTriple_descriptionCode {n : ℕ}
    (permutations : Fin 3 → Equiv.Perm (Fin n)) (accuracy : ℕ) (suffix : List Bool) :
    compressionTriple (descriptionCode n accuracy (fixedPermutationBits permutations ++ suffix)) =
      permutationCode n (List.ofFn fun i => (permutations 0 i).val + 1)
        (List.ofFn fun i => (permutations 1 i).val + 1)
        (List.ofFn fun i => (permutations 2 i).val + 1) := by
  unfold compressionTriple
  rw [decoderRank_descriptionCode]
  simp only [descriptionCode, pairSnd_pair]
  exact fixedPermutationCode_bits permutations suffix

end Sandwich
