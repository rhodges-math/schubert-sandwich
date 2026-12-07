import SchubertSandwich.RangeAvoidance.UniformTreeRefutationFP

/-!
# NP certificates for uniform tree-wire invalidity

A refutation certificate stores a unary level, one side bit, a path and a fixed-width candidate.
Its linear width bound and the local polynomial-time checker give membership in the class NP.
-/

namespace RangeAvoidance

open Complexity
open LinearProgramming

/-- Uniform invalidity of the fixed first-tree-record wire. -/
def failureInvalidLanguage (C : List Bool → List Bool) (m : List Bool → ℕ)
    (input code : List Bool → List Bool) : Language :=
  {z | ¬EncodedFailureValid (iteratedMap (uniformTransition C m (input z))) (code z)}

/-- The four-field local certificate is interpreted against its natural query argument. -/
def failureRefutationTest (C : List Bool → List Bool) (m : List Bool → ℕ)
    (input code : List Bool → List Bool) (query certificate : List Bool) : Prop :=
  let level := (pairFst certificate).length
  let side := ((pairFst (pairSnd certificate))[0]?).getD false
  let path := pairFst (pairSnd (pairSnd certificate))
  let candidate := pairSnd (pairSnd (pairSnd certificate))
  let width := m (input query)
  level ≤ 2 * width + 1 ∧ path.length ≤ 2 * width + 1 ∧
    failureCodeRefutes (iteratedMap (uniformTransition C m (input query))) (code query)
      level side path ⟨fitTo width candidate, length_fitTo _ _⟩

/-- The ordinary paired verifier language for local first-record refutations. -/
def failureRefutationLanguage (C : List Bool → List Bool) (m : List Bool → ℕ)
    (input code : List Bool → List Bool) : Language :=
  {z | failureRefutationTest C m input code (pairFst z) (pairSnd z)}

/-- The four-field local-refutation verifier runs in ordinary polynomial time. -/
theorem failureRefutationLanguage_mem_P {C input code : List Bool → List Bool}
    {m : List Bool → ℕ} (hC : C ∈ FP) (hm : UnaryFn m) (hinput : input ∈ FP)
    (hcode : code ∈ FP) : failureRefutationLanguage C m input code ∈ P := by
  have hinputCtx := mem_FP_comp pairFst_mem_FP hinput
  have hcodeCtx := mem_FP_comp pairFst_mem_FP hcode
  have hwidth := hm.comp hinputCtx
  have hheight := ((UnaryFn.const 2).mul hwidth).add (UnaryFn.const 1)
  have hrest := mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP
  have htail := mem_FP_comp hrest pairSnd_mem_FP
  have hlevel := UnaryFn.length (mem_FP_comp pairSnd_mem_FP pairFst_mem_FP)
  have hside := getBit_mem_FP (mem_FP_comp hrest pairFst_mem_FP) (UnaryFn.const 0)
  have hpath := mem_FP_comp htail pairFst_mem_FP
  have hcandidate := fitTo_mem_FP hwidth (mem_FP_comp htail pairSnd_mem_FP)
  have hlocal := failureCodeRefutes_fpPred hC hm hinputCtx hcodeCtx hpath hcandidate
    hlevel hside (fun z => length_fitTo _ _)
  exact RelativizedClasses.mem_P_of_fpPred
    ((FPPred.le hlevel hheight).and ((FPPred.le (UnaryFn.length hpath) hheight).and hlocal))

/-- First-record invalidity has polynomially bounded certificates over a P verifier. -/
theorem failureInvalid_mem_polyExistsClass_P {C input code : List Bool → List Bool}
    {m : List Bool → ℕ} (hC : C ∈ FP) (hm : UnaryFn m) (hinput : input ∈ FP)
    (hcode : code ∈ FP) : failureInvalidLanguage C m input code ∈ polyExistsClass P := by
  obtain ⟨bound, hbound⟩ := RelativizedClasses.unaryFn_polynomial_bound (hm.comp hinput)
  let certificateBound : Polynomial ℕ := 9 * bound + 12
  refine ⟨certificateBound, failureRefutationLanguage C m input code,
    failureRefutationLanguage_mem_P hC hm hinput hcode, ?_⟩
  ext z
  constructor
  · intro hinvalid
    obtain ⟨level, hlevel, side, path, hpath, candidate, hbad⟩ :=
      (encodedFailureInvalid_iff_refutation (iteratedMap (uniformTransition C m (input z)))
        (code z)).mp hinvalid
    let certificate := pair (List.replicate level true) (pair [side] (pair path candidate.val))
    refine ⟨certificate, ?_, ?_⟩
    · have hlength := candidate.property
      have hsize := hbound z
      simp only [certificate, pair_length, List.length_replicate, List.length_cons,
        List.length_nil, hlength, certificateBound, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_ofNat]
      omega
    · change failureRefutationTest C m input code (pairFst (pair z certificate))
        (pairSnd (pair z certificate))
      rw [pairFst_pair, pairSnd_pair]
      simp only [failureRefutationTest, certificate, pairFst_pair, pairSnd_pair,
        List.length_replicate, List.getElem?_cons_zero, Option.getD_some]
      refine ⟨hlevel, hpath, ?_⟩
      have hnormalized : (⟨fitTo (m (input z)) candidate.val, length_fitTo _ _⟩ :
          List.Vector Bool (m (input z))) = candidate := by
        apply List.Vector.toList_injective
        exact fitTo_of_length candidate.property
      rw [hnormalized]
      exact hbad
  · rintro ⟨certificate, _, hcheck⟩
    change failureRefutationTest C m input code (pairFst (pair z certificate))
      (pairSnd (pair z certificate)) at hcheck
    rw [pairFst_pair, pairSnd_pair] at hcheck
    exact (encodedFailureInvalid_iff_refutation (iteratedMap (uniformTransition C m (input z)))
      (code z)).mpr ⟨_, hcheck.1, _, _, hcheck.2.1, _, hcheck.2.2⟩

/-- Uniform first-record invalidity belongs to the machine-defined class NP. -/
theorem failureInvalidLanguage_mem_NP {C input code : List Bool → List Bool}
    {m : List Bool → ℕ} (hC : C ∈ FP) (hm : UnaryFn m) (hinput : input ∈ FP)
    (hcode : code ∈ FP) : failureInvalidLanguage C m input code ∈ NP :=
  RelativizedClasses.polyExistsClass_P_subset_NP
    (failureInvalid_mem_polyExistsClass_P hC hm hinput hcode)

end RangeAvoidance
