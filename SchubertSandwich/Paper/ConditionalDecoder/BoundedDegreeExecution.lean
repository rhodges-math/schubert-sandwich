import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.BoundedBitScan
import SchubertSandwich.Paper.ConditionalDecoder.RecordDegreeWords
import SchubertSandwich.Paper.ConditionalDecoder.RoundingPairWords

/-! # The exact degree scan keeps one bounded local state before root approximation -/

namespace Sandwich

open Complexity PolynomialSystems RelativizedClasses

/-- Magnitude bits fit the descending scan and only the leading nonzero coefficient enters the next
stage. -/
theorem recordEvaluatesWithin_degreeScan (program : RecordWordProgram)
    (coefficientFor foundDegree : List Bool → List Bool) (record budget : ℕ)
      (metadata : List Bool)
    (polynomial : Polynomial ℤ) (nonzero : polynomial ≠ 0) {width cap : ℕ}
    (hcap : polynomial.natDegree ≤ cap)
    (hwidth : (polynomial.coeff polynomial.natDegree).natAbs < 2 ^ width)
    (hact : ∀ d i seen, let frame := degreeScanFrame record d width i metadata seen
      program.action frame = degreeScanAction coefficientFor foundDegree frame)
    (hresume : ∀ d i seen bit,
      let request := pair (degreeScanFrame record d width i metadata seen) [bit]
      program.resume request = degreeScanResume request)
    (hindex : program.index = phasedRecordIndex)
    (fits : ∀ d ≤ cap, ∀ i ≤ width, ∀ seen,
      (degreeScanFrame record d width i metadata seen).length ≤ budget)
    (rankFound : program.controller.index (foundDegree (pair metadata polynomial.natDegree.bits)) =
      recordPhaseRank 4 record 3)
    (hchild : ∀ d ≤ cap, ∀ i : Fin width,
      let child := coefficientFor (pair metadata (pair d.bits i.val.bits))
      program.controller.index child < recordPhaseRank 4 record 3 ∧
      RecordEvaluatesWithin (controller := program.controller) id budget child
        (signedCoefficientBit (polynomial.coeff d) (i.val + 1)))
    (answer : Bool)
    (hnext : RecordEvaluatesWithin (controller := program.controller) id budget
      (foundDegree (pair metadata polynomial.natDegree.bits)) answer) :
    RecordEvaluatesWithin (controller := program.controller) id budget
      (degreeScanFrame record cap width 0 metadata false) answer := by
  let frame (d i : ℕ) (seen : Bool) := degreeScanFrame record d width i metadata seen
  let rank := recordPhaseRank 4 record 3
  have action (d i : ℕ) (seen : Bool) :
      program.controller.localAction (frame d i seen) =
        .decode (degreeScanAction coefficientFor foundDegree (degreeScanFrame record d width i
          metadata seen)) := by
    change RecordAction.decode (program.action (degreeScanFrame record d width i metadata seen)) = _
    rw [hact]
  have resume (d i : ℕ) (seen bit : Bool) :
      program.controller.resume (frame d i seen) bit = frame d (if bit then 0 else i + 1) bit := by
    change program.resume (pair (degreeScanFrame record d width i metadata seen) [bit]) = _
    rw [hresume, degreeScanResume_spec]
  have ranks (d i : ℕ) (seen : Bool) : program.controller.index (frame d i seen) = rank := by
    change Nat.fromBitsLE (program.index _) = _
    rw [hindex]
    exact phasedRecordIndex_spec true true _ _
  have finished : RecordEvaluatesWithin (controller := program.controller) id budget
      (frame polynomial.natDegree 0 true) answer := by
    refine RecordEvaluatesWithin.next (code := id) (frame := frame polynomial.natDegree 0 true)
      (after := foundDegree (pair metadata polynomial.natDegree.bits)) (fits _ hcap _
        (Nat.zero_le _) true)
      ?_ ?_ hnext
    · rw [action, degreeScanAction_spec]
      rfl
    · rw [ranks]
      exact rankFound
  have run (d : ℕ) : d ≤ cap → polynomial.natDegree ≤ d →
      RecordEvaluatesWithin (controller := program.controller) id budget (frame d 0 false)
        answer := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro hle hnat
      let child (i : Fin width) := coefficientFor (pair metadata (pair d.bits i.val.bits))
      let bits (i : Fin width) := signedCoefficientBit (polynomial.coeff d) (i.val + 1)
      apply RecordEvaluatesWithin.scanFirstTrue program.controller id (rank := rank)
        bits (fun i => frame d i false) child answer
        (fun i hi => fits d hle i hi false) (fun i => ranks d i false)
      · intro i
        rw [action, degreeScanAction_spec]
        simp [RecordAction.decode, i.isLt, child, frame]
      · exact hchild d hle
      · intro i
        exact resume d i.val false false
      · intro i
        rw [resume, ranks]
      · intro i hb
        have hd : d = polynomial.natDegree := by
          by_contra h
          have hlt := lt_of_le_of_ne hnat (fun he => h he.symm)
          have hz := Polynomial.coeff_eq_zero_of_natDegree_lt hlt
          simp [bits, hz, signedCoefficientBit] at hb
        subst d
        rw [resume]
        exact finished
      · intro allFalse
        have hd : polynomial.natDegree < d := by
          apply lt_of_le_of_ne hnat
          intro he
          have hlead : polynomial.coeff polynomial.natDegree ≠ 0 :=
            Polynomial.leadingCoeff_ne_zero.mpr nonzero
          obtain ⟨i, hi, hbit⟩ := (signedMagnitude_nonzero_iff hwidth).mp hlead
          have hfalse := allFalse ⟨i, hi⟩
          unfold bits at hfalse
          rw [← he, hbit] at hfalse
          cases hfalse
        have prev := ih (d - 1) (by omega) (by omega) (by omega)
        refine RecordEvaluatesWithin.next (code := id) (frame := frame d width false)
          (after := frame (d - 1) 0 false) (fits d hle width le_rfl false) ?_
          (by rw [ranks, ranks]) prev
        rw [action, degreeScanAction_spec]
        simp [RecordAction.decode, hd.pos.ne', frame]
  exact run cap le_rfl hcap

end Sandwich
