import SchubertSandwich.Paper.ThresholdPacking
import SchubertSandwich.Paper.RawPointwise

/-! # Meaning and size of ordered threshold certificates

Strictly ordered certificate blocks are distinct members of one lower-witness set.
Conversely, an increasing enumeration of any sufficiently large lower-witness set
gives a certificate whose length is bounded by one fixed polynomial.
-/

noncomputable section

namespace Sandwich

open Complexity CubeCovers Encodings LinearProgramming RelativizedClasses

attribute [local irreducible] rawLower rawUpper rawSeedLength rawWitnessLength inputRank

/-- The exact certificate-size budget, using the input's fixed polynomial threshold bound. -/
def thresholdCertificateBudget (bound : Polynomial ℕ) (input : List Bool) : ℕ :=
  let prepared := accuracyPair (thresholdTriple input) 1
  2 * rawSeedLength prepared + 2 * bound.eval input.length +
    bound.eval input.length * rawWitnessLength prepared + 4

/-- The certificate-size budget is polynomial-time in unary. -/
theorem thresholdCertificateBudget_unary (bound : Polynomial ℕ) :
    UnaryFn (thresholdCertificateBudget bound) := by
  have hprepared : (fun input => accuracyPair (thresholdTriple input) 1) ∈ FP :=
    mem_FP_pair pairFst_mem_FP (constFn_mem_FP [true])
  exact ((((UnaryFn.const 2).mul (rawSeedLength_unary.comp hprepared)).add
    ((UnaryFn.const 2).mul (polynomialLength_unary bound))).add
      ((polynomialLength_unary bound).mul (rawWitnessLength_unary.comp hprepared))).add
        (UnaryFn.const 4)

/-- Every accepted threshold certificate proves the bounded positive coefficient comparison. -/
theorem thresholdVerifier_sound (bound : Polynomial ℕ) (code : List Bool)
    (h : code ∈ thresholdVerifier bound) : pairFst code ∈ boundedSchubertThreshold bound := by
  have hv := h
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ at hv
  obtain ⟨hinput, hpositive, hbound, hseed, _, haccepted, hordered⟩ := hv
  let prepared := thresholdPrepared code
  let width := rawWitnessLength prepared
  let count := thresholdCertificateCount code
  let R : Fin (rawSeedLength prepared) → Bool := fun i =>
    (thresholdCertificateSeed code).get (i.cast hseed.symm)
  have hR : List.ofFn R = thresholdCertificateSeed code :=
    (List.ofFn_congr hseed (thresholdCertificateSeed code).get).symm.trans
      (List.ofFn_get (thresholdCertificateSeed code))
  let witnesses : Fin count → List.Vector Bool width := fun i =>
    ⟨thresholdCertificateWitness code i.val, length_thresholdCertificateWitness code i.val⟩
  have hlist : (List.ofFn witnesses).Pairwise (· < ·) := by
    rw [List.pairwise_ofFn]
    intro i j hij
    exact hordered i.val i.isLt j.val j.isLt hij
  have hmem : ∀ w ∈ List.ofFn witnesses,
      rawLower (verifierCode prepared (List.ofFn R) w.val) = true := by
    intro w hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    rw [hR]
    exact haccepted i.val i.isLt
  have hcount : count ≤ (acceptedBits
      (fun bits => rawLower (verifierCode prepared (List.ofFn R) bits)) width).card :=
    (le_acceptedBits_card_iff_ordered _ width count).mpr
      ⟨List.ofFn witnesses, List.length_ofFn, hlist, hmem⟩
  have hpoint := (raw_sandwich_pointwise prepared R).2.1
  have hcoefficient : count ≤ schubert (thresholdTriple (pairFst code)) := by
    have hle := hcount.trans hpoint
    simpa only [prepared, thresholdPrepared, wireCoefficient_accuracyPair] using hle
  have hvalue : thresholdValue (pairFst code) = count := by
    rw [← hinput, thresholdValue_code]
  change (((pairFst code = thresholdCode (thresholdTriple (pairFst code))
      (thresholdValue (pairFst code)) ∧ 0 < thresholdValue (pairFst code)) ∧
    thresholdValue (pairFst code) ≤ schubert (thresholdTriple (pairFst code))) ∧ _)
  rw [hvalue]
  exact ⟨⟨⟨hinput.symm, hpositive⟩, hcoefficient⟩, hbound⟩

/-- An adequate lower count supplies a polynomial-size ordered threshold certificate. -/
theorem thresholdCertificate_of_count (bound : Polynomial ℕ) (input seed : List Bool)
    (count : ℕ)
    (hinput : thresholdCode (thresholdTriple input) count = input)
    (hpositive : 0 < count) (hbound : count ≤ bound.eval input.length)
    (hseed : seed.length = rawSeedLength (accuracyPair (thresholdTriple input) 1))
    (hcount : count ≤ (acceptedBits
      (fun bits => rawLower (verifierCode (accuracyPair (thresholdTriple input) 1) seed bits))
      (rawWitnessLength (accuracyPair (thresholdTriple input) 1))).card) :
    ∃ certificate : List Bool,
      certificate.length ≤ thresholdCertificateBudget bound input ∧
        pair input certificate ∈ thresholdVerifier bound := by
  let prepared := accuracyPair (thresholdTriple input) 1
  let width := rawWitnessLength prepared
  obtain ⟨ordered, hlength, horder, haccepted⟩ :=
    (le_acceptedBits_card_iff_ordered _ width count).mp hcount
  let witnesses : Fin count → List.Vector Bool width := fun i =>
    ordered.get (i.cast hlength.symm)
  let certificate := thresholdCertificateCode seed witnesses
  let code := pair input certificate
  have hfields := thresholdCertificateCode_fields input seed witnesses
  change thresholdCertificateSeed code = seed ∧ thresholdCertificateCount code = count ∧
    (thresholdCertificateBody code).length = count * width at hfields
  have hfirst : pairFst code = input := pairFst_pair _ _
  have hprepared : thresholdPrepared code = prepared := by
    simp only [code, thresholdPrepared, pairFst_pair, prepared]
  have hread (i : Fin count) : thresholdCertificateWitness code i.val = (witnesses i).val :=
    thresholdCertificateWitness_code input seed witnesses rfl i
  refine ⟨certificate, ?_, ?_⟩
  · rw [thresholdCertificateCode_length, hseed]
    change 2 * rawSeedLength prepared + 2 * count + count * width + 4 ≤
      2 * rawSeedLength prepared + 2 * bound.eval input.length +
        bound.eval input.length * width + 4
    have hprod := Nat.mul_le_mul_right width hbound
    omega
  · change code ∈ thresholdVerifier bound
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    rw [hfirst, hfields.2.1, hfields.1, hfields.2.2, hprepared]
    refine ⟨hinput, hpositive, hbound, hseed, rfl, ?_, ?_⟩
    · intro i hi
      rw [hread ⟨i, hi⟩]
      exact haccepted (witnesses ⟨i, hi⟩) (List.get_mem _ _)
    · intro i hi j hj hij
      rw [hread ⟨i, hi⟩, hread ⟨j, hj⟩]
      exact horder.rel_get_of_lt (show (⟨i, hi⟩ : Fin count).cast hlength.symm <
        (⟨j, hj⟩ : Fin count).cast hlength.symm from hij)

end Sandwich
