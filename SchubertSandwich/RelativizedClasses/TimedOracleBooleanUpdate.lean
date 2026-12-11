import SchubertSandwich.RelativizedClasses.TimedOracleFanout
import SchubertSandwich.RelativizedClasses.TimedOraclePrecomp
import SchubertSandwich.RelativizedClasses.TimedOraclePostcomp
import Complexitylib.Classes.P
import Complexitylib.Models.TuringMachine.OutputBounds

/-! # Updating a word by one clocked Boolean oracle operation -/

namespace RelativizedClasses.TimedOracleMachine

open Complexity

private def updatePairedWord (update : List Bool → List Bool) (word : List Bool) : List Bool :=
  update (pair (pairFst word) (pairFst (pairSnd word)))

private theorem updatePairedWord_mem_FP {update : List Bool → List Bool} (h : update ∈ FP) :
    updatePairedWord update ∈ FP :=
  mem_FP_comp (Cobham.pairFn_mem_FP pairFst_mem_FP (mem_FP_comp pairSnd_mem_FP pairFst_mem_FP)) h

/-- A prepared test followed by a Boolean branch update has polynomial
ordinary overhead and linear overhead in the oracle test's measured time. -/
theorem exists_booleanUpdateMachine {query update : List Bool → List Bool}
    (hq : query ∈ FP) (hu : update ∈ FP) :
    ∃ p : Polynomial ℕ, ∀ {k : ℕ} (D : TimedOracleMachine k),
      ∃ l : ℕ, ∃ M : TimedOracleMachine l,
        ∀ (oracle : Language) (raw input advice : List Bool) (bit : Bool) (time : ℕ),
          query raw = pair input advice →
          D.PrintsWithin oracle input advice [bit] time →
          M.PrintsWithin oracle raw [] (update (pair [bit] raw))
            (p.eval raw.length + 384 * time) := by
  obtain ⟨a, prepare, q, hpre⟩ := mem_FP_iff_computesInTime_polynomial.mp hq
  obtain ⟨b, post, u, hpost⟩ := mem_FP_iff_computesInTime_polynomial.mp (updatePairedWord_mem_FP hu)
  have hwrapFP : (fun x => pair x []) ∈ FP := Cobham.pairFn_mem_FP id_mem_FP (constFn_mem_FP [])
  obtain ⟨j, wrap, w, hwrap⟩ := mem_FP_iff_computesInTime_polynomial.mp hwrapFP
  let inputWidth : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
  let resultWidth : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C 6
  let testWork : Polynomial ℕ := Polynomial.C 15 * q + Polynomial.C 96
  let fanoutWork : Polynomial ℕ := Polynomial.C 24 *
    (Polynomial.X + testWork + Polynomial.C 2) + Polynomial.C 60
  let stepWork : Polynomial ℕ := Polynomial.C 2 * w + Polynomial.C 3 * inputWidth +
    Polynomial.C 2 * fanoutWork + resultWidth + Polynomial.C 29
  let total : Polynomial ℕ := Polynomial.C 2 * stepWork + Polynomial.C 2 * resultWidth +
    u.comp resultWidth + Polynomial.C 15
  refine ⟨total, fun {k} D => ?_⟩
  let testOnRaw := precomposePlain prepare D.callOnPair
  let ask := precomposePlain wrap testOnRaw.pairedCallWithInputTM
  let machine := ask.postcomposePlain post
  refine ⟨_, machine, fun oracle raw input advice bit time hpair htest => ?_⟩
  obtain ⟨t, ht, h⟩ := htest
  have hcall := D.callOnPair_printsWithin oracle h
  have hcall' : D.callOnPair.PrintsWithin oracle (query raw) [] [bit]
      (5 * input.length + 4 * advice.length + 2 * t + 1 + 32) := by
    rw [hpair]
    exact hcall
  have horiginal := precomposePlain_printsWithin oracle hpre raw hcall'
  obtain ⟨v, hv, hrun⟩ := horiginal
  have hlen : input.length + advice.length ≤ q.eval raw.length := by
    have he := TM.ComputesInTime.output_length_le hpre raw
    rw [hpair, pair_length] at he
    omega
  have hqueryLength : (query raw).length ≤ q.eval raw.length :=
    TM.ComputesInTime.output_length_le hpre raw
  have hv' : v ≤ testWork.eval raw.length + 4 * time := by
    simp only [List.length_cons, List.length_nil] at hv
    simp only [testWork, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    omega
  have hf := pairedCallWithInputTM_printsWithin testOnRaw oracle hrun
  have hf' : testOnRaw.pairedCallWithInputTM.PrintsWithin oracle (pair raw []) []
      (pair [bit] (pair raw [])) (fanoutWork.eval raw.length + 96 * time) := by
    obtain ⟨s, hs, h⟩ := hf
    refine ⟨s, hs.trans ?_, h⟩
    simp only [fanoutWork, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_add,
      Polynomial.eval_mul, List.length_nil, List.length_cons]
    omega
  have hpairWidth : (pair raw []).length = inputWidth.eval raw.length := by
    simp [inputWidth, pair_length]
  have hresultWidth : (pair [bit] (pair raw [])).length = resultWidth.eval raw.length := by
    simp [resultWidth, pair_length]
    omega
  have hstep := precomposePlain_printsWithin oracle hwrap raw hf'
  have hstep' : ask.PrintsWithin oracle raw [] (pair [bit] (pair raw []))
      (stepWork.eval raw.length + 192 * time) := by
    obtain ⟨s, hs, h⟩ := hstep
    refine ⟨s, hs.trans ?_, h⟩
    simp only [stepWork, hpairWidth, hresultWidth, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C]
    omega
  have htotal := postcomposePlain_printsWithin oracle hstep' hpost
  obtain ⟨s, hs, h⟩ := htotal
  refine ⟨s, hs.trans ?_, ?_⟩
  · simp only [total, hresultWidth, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp]
    omega
  · simpa only [updatePairedWord, pairFst_pair, pairSnd_pair] using h

end RelativizedClasses.TimedOracleMachine
