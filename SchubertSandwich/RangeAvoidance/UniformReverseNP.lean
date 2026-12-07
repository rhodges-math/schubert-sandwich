import SchubertSandwich.RangeAvoidance.UniformReverseFP
import SchubertSandwich.RangeAvoidance.FailureRecordReverse
import SchubertSandwich.RelativizedClasses.CertificatesNP

/-!
# NP membership of uniform reverse-record invalidity

A refutation certificate contains a unary stage and one fixed-width candidate predecessor. Its
length is at most three times the state width plus two, and its checker is polynomial-time.
-/

namespace RangeAvoidance

open Complexity
open LinearProgramming

/-- Uniform invalidity of a fixed reverse-record code, with prescribed all-false padding. -/
def reverseInvalidLanguage (C : List Bool → List Bool) (m : List Bool → ℕ)
    (input state bits code : List Bool → List Bool) : Language :=
  {z | ¬EncodedReverseValid (uniformTransition C m (input z)) (zeroWord (m (input z)))
    ⟨fitTo (m (input z)) (state z), length_fitTo _ _⟩
    ⟨fitTo (m (input z)) (bits z), length_fitTo _ _⟩ (code z)}

/-- Check one stage-and-predecessor certificate against one uniform reverse-record query. -/
def reverseRefutationTest (C : List Bool → List Bool) (m : List Bool → ℕ)
    (input state bits code : List Bool → List Bool) (query certificate : List Bool) : Prop :=
    let stage := (pairFst certificate).length
    let width := m (input query)
    stage < width + 1 ∧
      EncodedReverseRefutes (uniformTransition C m (input query)) (zeroWord width)
        ⟨fitTo width (state query), length_fitTo _ _⟩
        ⟨fitTo width (bits query), length_fitTo _ _⟩ (code query) stage
        ⟨fitTo width (pairSnd certificate), length_fitTo _ _⟩

/-- The paired-input language of the ordinary local refutation verifier. -/
def reverseRefutationLanguage (C : List Bool → List Bool) (m : List Bool → ℕ)
    (input state bits code : List Bool → List Bool) : Language :=
  {z | reverseRefutationTest C m input state bits code (pairFst z) (pairSnd z)}

/-- The prescribed all-false padding word is a uniform polynomial-time bitstring function. -/
theorem zeroWord_mem_FP {width : List Bool → ℕ} (hwidth : UnaryFn width) :
    (fun z => (zeroWord (width z)).val) ∈ FP := by
  apply mem_FP_of_eq (hwidth.replicate_mem_FP false)
  intro z
  change List.replicate (width z) false = (zeroWord (width z)).toList
  rw [zeroWord, List.Vector.toList_ofFn, List.ofFn_const]

/-- The local-refutation language has an ordinary polynomial-time deterministic verifier. -/
theorem reverseRefutationLanguage_mem_P {C input state bits code : List Bool → List Bool}
    {m : List Bool → ℕ} (hC : C ∈ FP) (hm : UnaryFn m) (hinput : input ∈ FP)
    (hstate : state ∈ FP) (hbits : bits ∈ FP) (hcode : code ∈ FP) :
    reverseRefutationLanguage C m input state bits code ∈ P := by
  have hinputCtx := mem_FP_comp pairFst_mem_FP hinput
  have hwidth := hm.comp hinputCtx
  have hstateCtx := fitTo_mem_FP hwidth (mem_FP_comp pairFst_mem_FP hstate)
  have hbitsCtx := fitTo_mem_FP hwidth (mem_FP_comp pairFst_mem_FP hbits)
  have hcodeCtx := mem_FP_comp pairFst_mem_FP hcode
  have hcandidate := fitTo_mem_FP hwidth (mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP)
  have hstage := UnaryFn.length (mem_FP_comp pairSnd_mem_FP pairFst_mem_FP)
  have hcheck := encodedReverseRefutes_fpPred hC hm hinputCtx (zeroWord_mem_FP hwidth)
    hstateCtx hbitsCtx hcodeCtx hcandidate hstage
    (fun z => List.Vector.toList_length _) (fun z => length_fitTo _ _)
    (fun z => length_fitTo _ _) (fun z => length_fitTo _ _)
  exact RelativizedClasses.mem_P_of_fpPred
    ((FPPred.lt hstage (hwidth.add (UnaryFn.const 1))).and hcheck)

/-- Reverse invalidity has bounded polynomial certificates over a polynomial-time language. -/
theorem reverseInvalid_mem_polyExistsClass_P
    {C input state bits code : List Bool → List Bool} {m : List Bool → ℕ}
    (hC : C ∈ FP) (hm : UnaryFn m) (hinput : input ∈ FP)
    (hstate : state ∈ FP) (hbits : bits ∈ FP) (hcode : code ∈ FP) :
    reverseInvalidLanguage C m input state bits code ∈ polyExistsClass P := by
  obtain ⟨bound, hbound⟩ := RelativizedClasses.unaryFn_polynomial_bound (hm.comp hinput)
  let certificateBound : Polynomial ℕ := 3 * bound + 2
  refine ⟨certificateBound, reverseRefutationLanguage C m input state bits code,
    reverseRefutationLanguage_mem_P hC hm hinput hstate hbits hcode, ?_⟩
  ext z
  constructor
  · intro hinvalid
    obtain ⟨stage, hstage, candidate, hbad⟩ :=
      (encodedReverseInvalid_iff_refutation (uniformTransition C m (input z))
        (zeroWord (m (input z)))
        ⟨fitTo (m (input z)) (state z), length_fitTo _ _⟩
        ⟨fitTo (m (input z)) (bits z), length_fitTo _ _⟩ (code z)).mp hinvalid
    let certificate := pair (List.replicate stage true) candidate.val
    refine ⟨certificate, ?_, ?_⟩
    · have hlength := candidate.property
      have hsize := hbound z
      simp only [certificate, pair_length, List.length_replicate, hlength,
        certificateBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
      omega
    · change reverseRefutationTest C m input state bits code (pairFst (pair z certificate))
        (pairSnd (pair z certificate))
      rw [pairFst_pair, pairSnd_pair]
      simp only [reverseRefutationTest, certificate, pairFst_pair, pairSnd_pair,
        List.length_replicate]
      refine ⟨hstage, ?_⟩
      have hnormalized : (⟨fitTo (m (input z)) candidate.val, length_fitTo _ _⟩ :
          List.Vector Bool (m (input z))) = candidate := by
        apply List.Vector.toList_injective
        exact fitTo_of_length candidate.property
      rw [hnormalized]
      exact hbad
  · rintro ⟨certificate, _, hcheck⟩
    change reverseRefutationTest C m input state bits code (pairFst (pair z certificate))
      (pairSnd (pair z certificate)) at hcheck
    rw [pairFst_pair, pairSnd_pair] at hcheck
    have hcheck' : (pairFst certificate).length < m (input z) + 1 ∧
        EncodedReverseRefutes (uniformTransition C m (input z)) (zeroWord (m (input z)))
          ⟨fitTo (m (input z)) (state z), length_fitTo _ _⟩
          ⟨fitTo (m (input z)) (bits z), length_fitTo _ _⟩ (code z)
          (pairFst certificate).length
          ⟨fitTo (m (input z)) (pairSnd certificate), length_fitTo _ _⟩ := by
      exact hcheck
    exact (encodedReverseInvalid_iff_refutation (uniformTransition C m (input z))
      (zeroWord (m (input z)))
      ⟨fitTo (m (input z)) (state z), length_fitTo _ _⟩
      ⟨fitTo (m (input z)) (bits z), length_fitTo _ _⟩ (code z)).mpr
      ⟨(pairFst certificate).length, hcheck'.1,
        ⟨fitTo (m (input z)) (pairSnd certificate), length_fitTo _ _⟩, hcheck'.2⟩

/-- Uniform reverse-record invalidity belongs to the machine-defined class NP. -/
theorem reverseInvalidLanguage_mem_NP {C input state bits code : List Bool → List Bool}
    {m : List Bool → ℕ} (hC : C ∈ FP) (hm : UnaryFn m) (hinput : input ∈ FP)
    (hstate : state ∈ FP) (hbits : bits ∈ FP) (hcode : code ∈ FP) :
    reverseInvalidLanguage C m input state bits code ∈ NP :=
  RelativizedClasses.polyExistsClass_P_subset_NP
    (reverseInvalid_mem_polyExistsClass_P hC hm hinput hstate hbits hcode)

end RangeAvoidance
