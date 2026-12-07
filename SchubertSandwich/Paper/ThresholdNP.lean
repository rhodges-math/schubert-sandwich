import SchubertSandwich.Paper.ThresholdSemantics
import SchubertSandwich.Paper.RawSandwich
import SchubertSandwich.RelativizedClasses.CertificatesNP

/-! # Polynomially bounded Schubert thresholds belong to NP

Accuracy one gives a seed with the exact lower count. An increasing list of the
requested number of lower witnesses is a polynomial-size certificate, while every
accepted list is sound by the pointwise lower bound.
-/

noncomputable section

namespace Sandwich

open Complexity CubeCovers RelativizedClasses

private theorem exists_exact_lower_seed (input : List Bool) :
    ∃ seed : Fin (rawSeedLength (accuracyPair input 1)) → Bool,
      (acceptedBits (fun bits =>
        rawLower (verifierCode (accuracyPair input 1) (List.ofFn seed) bits))
        (rawWitnessLength (accuracyPair input 1))).card = schubert input := by
  classical
  let y := accuracyPair input 1
  let L := fun seed : Fin (rawSeedLength y) → Bool =>
    acceptedBits (fun bits => rawLower (verifierCode y (List.ofFn seed) bits))
      (rawWitnessLength y)
  let U := fun seed : Fin (rawSeedLength y) → Bool =>
    acceptedBits (fun bits => rawUpper (verifierCode y (List.ofFn seed) bits))
      (rawWitnessLength y)
  have hs := (raw_sandwich_counts y).2.2
  have hex : ∃ seed, (L seed).card = schubert input ∧ (U seed).card = schubert input := by
    by_contra hnone
    have hempty : (Finset.univ : Finset (Fin (rawSeedLength y) → Bool)).filter
        (fun seed => (L seed).card = schubert input ∧ (U seed).card = schubert input) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro seed _ hseed
      exact hnone ⟨seed, hseed⟩
    have hs' : 1 - ((2 : ℝ) ^ (1 : ℕ))⁻¹ ≤
        (((Finset.univ : Finset (Fin (rawSeedLength y) → Bool)).filter
          (fun seed => (L seed).card = schubert input ∧
            (U seed).card = schubert input)).card : ℝ) / (2 : ℝ) ^ rawSeedLength y := by
      simpa only [y, L, U, inputAccuracy_accuracyPair, wireCoefficient_accuracyPair] using hs
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div] at hs'
    norm_num at hs'
  obtain ⟨seed, hseed, _⟩ := hex
  exact ⟨seed, hseed⟩

/-- Every bounded positive threshold has a certificate within the explicit unary budget. -/
theorem thresholdCertificate_exists (bound : Polynomial ℕ) (input : List Bool)
    (h : input ∈ boundedSchubertThreshold bound) :
    ∃ certificate : List Bool,
      certificate.length ≤ thresholdCertificateBudget bound input ∧
        pair input certificate ∈ thresholdVerifier bound := by
  change (ThresholdCodeValid input ∧
    thresholdValue input ≤ schubert (thresholdTriple input)) ∧
      thresholdValue input ≤ bound.eval input.length at h
  obtain ⟨seed, hseed⟩ := exists_exact_lower_seed (thresholdTriple input)
  apply thresholdCertificate_of_count bound input (List.ofFn seed) (thresholdValue input)
    h.1.1.1.symm h.1.1.2 h.2 List.length_ofFn
  rw [hseed]
  exact h.1.2

/-- The positive Schubert threshold bounded by any fixed natural polynomial lies in NP. -/
theorem threshold_spec (bound : Polynomial ℕ) : boundedSchubertThreshold bound ∈ NP := by
  obtain ⟨budget, hbudget⟩ := unaryFn_polynomial_bound (thresholdCertificateBudget_unary bound)
  apply polyExistsClass_P_subset_NP
  refine ⟨budget, thresholdVerifier bound, thresholdVerifier_mem_P bound, ?_⟩
  ext input
  change input ∈ boundedSchubertThreshold bound ↔
    ∃ certificate, certificate.length ≤ budget.eval input.length ∧
      pair input certificate ∈ thresholdVerifier bound
  constructor
  · intro h
    obtain ⟨certificate, hlength, hverify⟩ := thresholdCertificate_exists bound input h
    exact ⟨certificate, hlength.trans (hbudget input), hverify⟩
  · rintro ⟨certificate, _, hverify⟩
    simpa only [pairFst_pair] using thresholdVerifier_sound bound (pair input certificate) hverify

end Sandwich
