import SchubertSandwich.Paper.ThresholdInput
import SchubertSandwich.Paper.RawPredicateFP
import SchubertSandwich.Encodings.NaturalBinaryOutput

/-! # Certificates for positive Schubert thresholds

A certificate contains one seed, a unary witness count, and that many fixed-width
lower witnesses. The count also determines the canonical binary threshold of the input.
-/

noncomputable section

namespace Sandwich

open Complexity Encodings LinearProgramming RelativizedClasses

/-- The Schubert input at accuracy one used by a threshold certificate. -/
def thresholdPrepared (code : List Bool) : List Bool :=
  accuracyPair (thresholdTriple (pairFst code)) 1

/-- The single seed shared by every listed witness. -/
def thresholdCertificateSeed (code : List Bool) : List Bool := pairFst (pairSnd code)

/-- The certificate's unary witness count. -/
def thresholdCertificateCount (code : List Bool) : ℕ :=
  (pairFst (pairSnd (pairSnd code))).length

/-- The concatenated fixed-width witness fields. -/
def thresholdCertificateBody (code : List Bool) : List Bool :=
  pairSnd (pairSnd (pairSnd code))

/-- One total fixed-width witness read from a threshold certificate. -/
def thresholdCertificateWitness (code : List Bool) (index : ℕ) : List Bool :=
  blockOf (rawWitnessLength (thresholdPrepared code)) (thresholdCertificateBody code) index

/-- Accuracy-one preparation is a polynomial-time operation. -/
theorem thresholdPrepared_mem_FP : thresholdPrepared ∈ FP :=
  mem_FP_pair (mem_FP_comp pairFst_mem_FP pairFst_mem_FP) (constFn_mem_FP [true])

/-- The shared seed is a polynomial-time projection. -/
theorem thresholdCertificateSeed_mem_FP : thresholdCertificateSeed ∈ FP :=
  mem_FP_comp pairSnd_mem_FP pairFst_mem_FP

/-- The witness count is polynomial-time in unary. -/
theorem thresholdCertificateCount_unary : UnaryFn thresholdCertificateCount :=
  UnaryFn.length (mem_FP_comp (mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP) pairFst_mem_FP)

/-- The concatenated witness fields are a polynomial-time projection. -/
theorem thresholdCertificateBody_mem_FP : thresholdCertificateBody ∈ FP :=
  mem_FP_comp (mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP) pairSnd_mem_FP

/-- Any unary-indexed certificate witness is read in polynomial time. -/
theorem thresholdCertificateWitness_mem_FP {Z : List Bool → List Bool} {I : List Bool → ℕ}
    (hZ : Z ∈ FP) (hI : UnaryFn I) :
    (fun z => thresholdCertificateWitness (Z z) (I z)) ∈ FP :=
  blockOf_mem_FP ((rawWitnessLength_unary.comp thresholdPrepared_mem_FP).comp hZ)
    (mem_FP_comp (f := Z) (g := thresholdCertificateBody) hZ thresholdCertificateBody_mem_FP) hI

/-- Every certificate field has precisely the common lower-witness width. -/
theorem length_thresholdCertificateWitness (code : List Bool) (index : ℕ) :
    (thresholdCertificateWitness code index).length = rawWitnessLength (thresholdPrepared code) :=
  length_blockOf _ _ _

/-- The certificate's unary count can also be written in canonical binary in polynomial time. -/
theorem thresholdCertificateCount_bits_mem_FP :
    (fun code => (thresholdCertificateCount code).bits) ∈ FP := by
  have hcount := thresholdCertificateCount_unary
  have hwidth := hcount.add (UnaryFn.const 2)
  have hfit (code : List Bool) :
      Fits (thresholdCertificateCount code + 2) (thresholdCertificateCount code : ℤ) := by
    apply fits_of_abs_le_two_pow
      (show |(thresholdCertificateCount code : ℤ)| ≤
        (2 : ℤ) ^ thresholdCertificateCount code from by
          rw [abs_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast (Nat.lt_two_pow_self (n := thresholdCertificateCount code)).le)
    omega
  simpa only [Int.toNat_natCast] using
    wordFn_toNat_bits_mem_FP (WordFn.ofNat hwidth hcount) hfit

end Sandwich
