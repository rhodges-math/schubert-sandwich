import SchubertSandwich.Paper.ThresholdVerifier
import SchubertSandwich.Paper.ThresholdLists

/-! # Exact encodings of ordered threshold certificates

A fixed list of witness vectors is written as consecutive equal-width blocks after
the shared seed and a unary count. The format has no separators between witnesses.
-/

namespace Sandwich

open Complexity LinearProgramming RelativizedClasses

/-- Encode one seed and a fixed-width list of threshold witnesses. -/
def thresholdCertificateCode {width count : ℕ} (seed : List Bool)
    (witnesses : Fin count → List.Vector Bool width) : List Bool :=
  pair seed (pair (List.replicate count true)
    ((List.range count).flatMap fun i =>
      if hi : i < count then (witnesses ⟨i, hi⟩).val else List.replicate width false))

/-- The encoded certificate has its exact framing and witness-body length. -/
theorem thresholdCertificateCode_fields {width count : ℕ} (input seed : List Bool)
    (witnesses : Fin count → List.Vector Bool width) :
    thresholdCertificateSeed (pair input (thresholdCertificateCode seed witnesses)) = seed ∧
      thresholdCertificateCount (pair input (thresholdCertificateCode seed witnesses)) = count ∧
      (thresholdCertificateBody (pair input
        (thresholdCertificateCode seed witnesses))).length = count * width := by
  simp only [thresholdCertificateSeed, thresholdCertificateCount, thresholdCertificateBody,
    thresholdCertificateCode, pairSnd_pair, pairFst_pair, List.length_replicate]
  refine ⟨True.intro, True.intro, ?_⟩
  apply length_flatMap_range_const
  intro i
  split_ifs with hi
  · exact (witnesses ⟨i, hi⟩).property
  · exact List.length_replicate

/-- Reading one encoded certificate block returns precisely that witness vector. -/
theorem thresholdCertificateWitness_code {width count : ℕ} (input seed : List Bool)
    (witnesses : Fin count → List.Vector Bool width)
    (hwidth : rawWitnessLength (accuracyPair (thresholdTriple input) 1) = width)
    (i : Fin count) :
    thresholdCertificateWitness (pair input (thresholdCertificateCode seed witnesses)) i.val =
      (witnesses i).val := by
  unfold thresholdCertificateWitness thresholdPrepared thresholdCertificateBody
    thresholdCertificateCode
  simp only [pairFst_pair, pairSnd_pair, hwidth]
  have hblocks (j : ℕ) :
      (if hj : j < count then (witnesses ⟨j, hj⟩).val else
        List.replicate width false).length = width := by
    split_ifs with hj
    · exact (witnesses ⟨j, hj⟩).property
    · exact List.length_replicate
  rw [blockOf_flatMap hblocks count i.val i.isLt, dite_eq_left i.isLt]

/-- The certificate length is linear in the seed, count, and concatenated witness length. -/
theorem thresholdCertificateCode_length {width count : ℕ} (seed : List Bool)
    (witnesses : Fin count → List.Vector Bool width) :
    (thresholdCertificateCode seed witnesses).length =
      2 * seed.length + 2 * count + count * width + 4 := by
  unfold thresholdCertificateCode
  rw [pair_length, pair_length, List.length_replicate]
  have hblocks (j : ℕ) :
      (if hj : j < count then (witnesses ⟨j, hj⟩).val else
        List.replicate width false).length = width := by
    split_ifs with hj
    · exact (witnesses ⟨j, hj⟩).property
    · exact List.length_replicate
  rw [length_flatMap_range_const count width _ hblocks]
  omega

end Sandwich
