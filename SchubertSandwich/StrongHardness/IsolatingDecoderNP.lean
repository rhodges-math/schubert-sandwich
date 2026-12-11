import SchubertSandwich.StrongHardness.IsolatingDecoderQuery
import SchubertSandwich.RelativizedClasses.Lengths
import SchubertSandwich.RelativizedClasses.DecisionBridge
import SchubertSandwich.RelativizedClasses.CertificatesNP
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.BinaryAddressDivision
import SchubertSandwich.StrongHardness.ClockBounds

/-! # Isolation queries form an NP language

A certificate for a query is the certified word paired with its certificate. The verifier
checks the length, the certificate bound, the polynomial-time check, the residue by binary
division, and the queried bit.
-/

namespace StrongHardness

open Complexity RelativizedClasses

/-- The polynomial-time verifier: a query paired with a word and its certificate. -/
def isolationVerifier (check : List Bool → Bool) (certLength : Polynomial ℕ) : Language :=
  {z | (pairFst (pairSnd z)).length = queryLength (pairFst z) ∧
    (pairSnd (pairSnd z)).length ≤
      certLength.eval (queryRank (pairFst z) + queryLength (pairFst z)) ∧
    check (certificateTuple (queryRank (pairFst z)) (queryLength (pairFst z))
      (pairFst (pairSnd z)) (pairSnd (pairSnd z))) = true ∧
    (¬ Nat.fromBitsLE (pairFst (pairSnd z)) % queryModulus (pairFst z) <
        queryResidue (pairFst z) ∧
      ¬ queryResidue (pairFst z) <
        Nat.fromBitsLE (pairFst (pairSnd z)) % queryModulus (pairFst z)) ∧
    (pairFst (pairSnd z))[queryIndex (pairFst z)]?.getD false = true}

private theorem fp_comp {f g : List Bool → List Bool} (hf : f ∈ FP) (hg : g ∈ FP) :
    (fun z => g (f z)) ∈ FP :=
  mem_FP_comp hf hg

/-- The verifier is a polynomial-time predicate. -/
theorem isolationVerifier_fpPred {check : List Bool → Bool}
    (hcheck : (fun x => [check x]) ∈ FP) (certLength : Polynomial ℕ) :
    FPPred (fun z => z ∈ isolationVerifier check certLength) := by
  have hx : pairFst ∈ FP := pairFst_mem_FP
  have hwit : pairSnd ∈ FP := pairSnd_mem_FP
  have hw := fp_comp hwit pairFst_mem_FP
  have hc := fp_comp hwit pairSnd_mem_FP
  have hrank : UnaryFn fun z => queryRank (pairFst z) :=
    UnaryFn.length (fp_comp hx pairFst_mem_FP)
  have hlen : UnaryFn fun z => queryLength (pairFst z) :=
    UnaryFn.length (fp_comp (fp_comp hx pairSnd_mem_FP) pairFst_mem_FP)
  have htail := fp_comp (fp_comp hx pairSnd_mem_FP) pairSnd_mem_FP
  have hfields := fp_comp htail pairFst_mem_FP
  have hP := fp_comp hfields pairFst_mem_FP
  have hR := fp_comp hfields pairSnd_mem_FP
  have hidx : UnaryFn fun z => queryIndex (pairFst z) :=
    UnaryFn.length (fp_comp htail pairSnd_mem_FP)
  have h1 := FPPred.eq (UnaryFn.length hw) hlen
  have h2 := FPPred.le (UnaryFn.length hc) (polynomial_eval_unary certLength (hrank.add hlen))
  have hinput : (fun z => certificateTuple (queryRank (pairFst z)) (queryLength (pairFst z))
      (pairFst (pairSnd z)) (pairSnd (pairSnd z))) ∈ FP :=
    Cobham.pairFn_mem_FP (hrank.replicate_mem_FP true)
      (Cobham.pairFn_mem_FP (hlen.replicate_mem_FP true) (Cobham.pairFn_mem_FP hw hc))
  have h3 := FPPred.of_flag (v := fun z => check (certificateTuple (queryRank (pairFst z))
    (queryLength (pairFst z)) (pairFst (pairSnd z)) (pairSnd (pairSnd z)))) (fp_comp hinput hcheck)
  have hmod := binaryAddressMod_mem_FP hw hP
  have h4a := (binaryAddressLt_fpPred hmod hR).not
  have h4b := (binaryAddressLt_fpPred hR hmod).not
  have h4 := h4a.and h4b
  simp only [Nat.fromBitsLE_bits] at h4
  have h5 := FPPred.getBit hw hidx
  exact (h1.and (h2.and (h3.and (h4.and h5)))).of_iff fun _ => Iff.rfl

/-- The verifier decides a language in `P`. -/
theorem isolationVerifier_mem_P {check : List Bool → Bool}
    (hcheck : (fun x => [check x]) ∈ FP) (certLength : Polynomial ℕ) :
    isolationVerifier check certLength ∈ P :=
  mem_P_of_fpPred (isolationVerifier_fpPred hcheck certLength)

/-- The certificate length bound for an isolation query of a given length. -/
noncomputable def isolationWitnessBound (certLength : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 2 * Polynomial.X + Polynomial.C 2 + certLength

private theorem rank_add_length_le (x : List Bool) :
    queryRank x + queryLength x ≤ x.length := by
  unfold queryRank queryLength
  rcases hu : unpair? x with _ | ⟨a, b⟩
  · rw [show pairSnd x = [] from by rw [pairSnd, hu]]
    have := pairFst_length_le x
    simpa [pairFst] using this
  · rw [unpair?_eq_some_iff.mp hu, pairFst_pair, pairSnd_pair, pair_length]
    have := pairFst_length_le b
    omega

/-- The isolation queries are the bounded existential over the verifier. -/
theorem isolationQueryLanguage_eq (check : List Bool → Bool) (certLength : Polynomial ℕ) :
    isolationQueryLanguage check certLength =
      polyExistsLang (isolationWitnessBound certLength) (isolationVerifier check certLength) := by
  ext x
  simp only [mem_polyExistsLang, isolationQueryLanguage, Set.mem_ofPred_eq, isolationVerifier,
    pairFst_pair, pairSnd_pair, CertifiedWord, isolationWitnessBound, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, wordValue_eq_fromBitsLE]
  constructor
  · rintro ⟨w, ⟨hwl, c, hcl, hc⟩, hres, hbit⟩
    refine ⟨pair w c, ?_, ?_⟩
    · have hmono : certLength.eval (queryRank x + queryLength x) ≤ certLength.eval x.length :=
        natPolynomial_eval_mono certLength (rank_add_length_le x)
      rw [pair_length]
      have := rank_add_length_le x
      omega
    · simp only [pairFst_pair, pairSnd_pair]
      exact ⟨hwl, hcl, hc, by omega, by rw [hbit]; rfl⟩
  · rintro ⟨wit, _, hwl, hcl, hc, ⟨hlt, hgt⟩, hbit⟩
    refine ⟨pairFst wit, ⟨hwl, pairSnd wit, hcl, hc⟩, by omega, ?_⟩
    revert hbit
    cases (pairFst wit)[queryIndex x]? <;> simp

/-- The isolation queries form an NP language. -/
theorem isolationQueryLanguage_mem_NP {check : List Bool → Bool}
    (hcheck : (fun x => [check x]) ∈ FP) (certLength : Polynomial ℕ) :
    isolationQueryLanguage check certLength ∈ NP := by
  rw [isolationQueryLanguage_eq]
  exact polyExistsClass_P_subset_NP
    ⟨_, _, isolationVerifier_mem_P hcheck certLength, rfl⟩

end StrongHardness
