import SchubertSandwich.RelativizedClasses.CertificateTime
import SchubertSandwich.RelativizedClasses.Certificates
import Complexitylib.Classes.NP

/-!
# Polynomial certificates in the machine-defined class NP

The bounded certificate machine guesses a fixed polynomial number of bits and runs the original
polynomial-time verifier. Its all-path halting bound and exact acceptance relation prove the
certificate-to-machine inclusion without changing the definition of NP.
-/

namespace RelativizedClasses

open Complexity

/-- Polynomial-time verification of fixed-polynomial-length certificates defines an NP language. -/
theorem fixedCertificate_mem_NP (bound : Polynomial ℕ) {language : Language}
    (hlanguage : language ∈ P) :
    {x | ∃ bits, bits.length = bound.eval x.length ∧ pair x bits ∈ language} ∈ NP := by
  classical
  let : DecidablePred (fun x => x ∈ language) := fun _ => Classical.propDecidable _
  have hflag : (fun x => [decide (x ∈ language)]) ∈ FP :=
    FPPred.flag_mem_FP (p := fun x => x ∈ language) (fpPred_of_mem_P hlanguage)
  obtain ⟨kv, verifier, verifyTime, hverify⟩ :=
    mem_FP_iff_computesInTime_polynomial.mp hflag
  obtain ⟨nf, budget, setupTime, hbudget⟩ :=
    mem_FP_iff_computesInTime_polynomial.mp (polynomialLength_unary bound)
  let machine := certificateMachine budget verifier
  let time := certificateRunTime bound setupTime verifyTime.eval
  have hrun : ∀ x choices,
      machine.halted (machine.trace (time x.length) choices (machine.initCfg x)) ∧
      ∃ bits, bits.length = bound.eval x.length ∧
        (machine.trace (time x.length) choices (machine.initCfg x)).output.HasOutput
          [decide (pair x bits ∈ language)] := by
    intro x choices
    exact (certificateMachine_hoareTime budget verifier bound setupTime hbudget hverify x)
      _ _ _ ⟨rfl, rfl, rfl⟩ choices
  refine Set.mem_iUnion.mpr
    ⟨(certificateTimePolynomial bound setupTime verifyTime).natDegree, ?_⟩
  refine ⟨(nf + 2) + (kv + 1) + 0, machine, time, ⟨?_, ?_⟩,
    certificateRunTime_bigO bound setupTime verifyTime⟩
  · intro x choices
    exact (hrun x choices).1
  · intro x
    constructor
    · rintro ⟨bits, hlength, hmember⟩
      obtain ⟨choices, houtput⟩ := certificateMachine_path budget verifier bound setupTime
        hbudget hverify x (fun i => (bits[i]?).getD false)
      have hprefix : choicePrefix (fun i => (bits[i]?).getD false) (bound.eval x.length) =
          bits := by
        rw [← hlength]
        exact choicePrefix_getD bits
      rw [hprefix] at houtput
      refine ⟨choices, (hrun x choices).1, ?_⟩
      have hcell := houtput.1 0 (by simp)
      simpa [hmember, Γ.ofBool] using hcell
    · rintro ⟨choices, _, haccept⟩
      obtain ⟨bits, hlength, houtput⟩ := (hrun x choices).2
      refine ⟨bits, hlength, ?_⟩
      by_contra hnot
      have hcell := houtput.1 0 (by simp)
      have hzero : (machine.trace (time x.length) choices (machine.initCfg x)).output.cells 1 =
          Γ.zero := by simpa [hnot, Γ.ofBool] using hcell
      cases haccept.symm.trans hzero

/-- Every bounded existential over a polynomial-time language lies in NP. -/
theorem polyExistsClass_P_subset_NP : polyExistsClass P ⊆ NP := by
  rintro language ⟨bound, verifier, hverify, rfl⟩
  have heq : polyExistsLang bound verifier =
      {x | ∃ bits, bits.length = (certificateBound bound).eval x.length ∧
        pair x bits ∈ certificateLanguage bound verifier} := by
    ext x
    exact polyExistsLang_iff_fixedCertificate bound verifier x
  rw [heq]
  exact fixedCertificate_mem_NP (certificateBound bound) (certificateLanguage_mem_P bound hverify)

end RelativizedClasses
