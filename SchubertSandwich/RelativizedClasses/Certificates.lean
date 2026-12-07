import SchubertSandwich.RelativizedClasses.DecisionBridge
import SchubertSandwich.RelativizedClasses.Lengths
import Complexitylib.Classes.PH

/-!
# Fixed-length encodings of bounded certificates

A certificate of length at most a polynomial bound is the first component of a longer paired word.
Zero filler in the second component makes every encoded certificate have one fixed polynomial
length.
-/

namespace RelativizedClasses

open Complexity

/-- The common length used for encodings of certificates bounded by `p`. -/
noncomputable def certificateBound (p : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 2 * p + Polynomial.C 2

/-- The fixed certificate length is twice its decoded length bound plus two delimiter bits. -/
theorem certificateBound_eval (p : Polynomial ℕ) (size : ℕ) :
    (certificateBound p).eval size = 2 * p.eval size + 2 := by
  simp only [certificateBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]

/-- Decode the first field of a fixed-length guessed certificate before applying the verifier. -/
def certificateLanguage (p : Polynomial ℕ) (verifier : Language) : Language :=
  {code | (pairFst (pairSnd code)).length ≤ p.eval (pairFst code).length ∧
    pair (pairFst code) (pairFst (pairSnd code)) ∈ verifier}

/-- The paired fixed-length certificate transformation preserves polynomial-time verification. -/
theorem certificateLanguage_mem_P (p : Polynomial ℕ) {verifier : Language}
    (hverify : verifier ∈ P) : certificateLanguage p verifier ∈ P := by
  have hwitness := mem_FP_comp pairSnd_mem_FP pairFst_mem_FP
  have hlength := FPPred.le (UnaryFn.length hwitness)
    ((polynomialLength_unary p).comp pairFst_mem_FP)
  have hmember := (fpPred_of_mem_P hverify).comp (mem_FP_pair pairFst_mem_FP hwitness)
  exact mem_P_of_fpPred (hlength.and hmember)

/-- A bounded certificate exists exactly when a certificate of the common fixed length exists. -/
theorem polyExistsLang_iff_fixedCertificate (p : Polynomial ℕ) (verifier : Language)
    (x : List Bool) :
    x ∈ polyExistsLang p verifier ↔
      ∃ bits, bits.length = (certificateBound p).eval x.length ∧
        pair x bits ∈ certificateLanguage p verifier := by
  constructor
  · rintro ⟨witness, hlength, hmember⟩
    refine ⟨pair witness (List.replicate (2 * (p.eval x.length - witness.length)) false),
      ?_, ?_⟩
    · rw [pair_length, List.length_replicate, certificateBound_eval]
      omega
    · simpa only [certificateLanguage, Set.mem_ofPred_eq, pairFst_pair, pairSnd_pair]
        using And.intro hlength hmember
  · rintro ⟨bits, _, hmember⟩
    have h : (pairFst bits).length ≤ p.eval x.length ∧ pair x (pairFst bits) ∈ verifier := by
      simpa only [certificateLanguage, Set.mem_ofPred_eq, pairFst_pair, pairSnd_pair] using hmember
    exact ⟨pairFst bits, h⟩

end RelativizedClasses
