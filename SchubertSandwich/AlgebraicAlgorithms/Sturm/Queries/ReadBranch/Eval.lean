import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.ReadBranch.Factors
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.ReadBranch.Retention
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.ReadBranch.Schedule

/-! # A specialized branch returns exactly the signed determinant query -/

namespace RelativizedClasses

open PolynomialSystems Polynomial

namespace SturmProjectionBranch

private theorem endpointRegisters_read {R : Type*} [CommRing R] (f : R →+* ℝ) (a b
    : SymbolicSturmRow R)
    (B : SturmProjectionBranch) (S : LayerSchedule) (input : Fin S.literalCount → Bool)
    (h : SturmEndpointSignReads f a b B.leftDegree B.rightDegree B.capacity B.columns
      (S.contents input S.depth) B.base) :
    let E := B.endpointFrame S
    let degrees := sturmRankDegrees (B.pivotFlags S input)
    SturmEndpointRegisterReads (q := B.q) (B.endpointRegisters S) (E.contents input E.depth) degrees
      (SignType.sign (f (a.coefficientSign B.leftDegree)))
      (SignType.sign (f (b.coefficientSign B.rightDegree))) (B.localFactorValue f a b degrees) := by
  intro E degrees
  constructor
  · intro bit
    simpa only [Fin.val_zero, Nat.zero_mul, Nat.zero_add, ite_true] using
      B.endpointLeading_read f a b S input h 0 bit
  · intro bit
    exact B.endpointLeading_read f a b S input h 1 bit
  · intro i
    have he := B.endpointMetadata_read S input i (1 : Fin 2)
    change E.contents input E.depth (i.val * 2 + 1) =
      (if i.val < degrees.length then decide (1 = 0 ∨ (degrees.getD i.val 0) % 2 = 1) else
        false) at he
    change E.contents input E.depth (2 * i.val + 1) = _
    rw [show 2 * i.val = i.val * 2 from Nat.mul_comm _ _, he]
    by_cases hi : i.val < degrees.length
    · simp only [hi, ite_true, Nat.reduceEqDiff, false_or]
    · rw [ite_eq_right hi, List.getD_eq_default _ _ (Nat.le_of_not_gt hi)]
      rfl
  · exact B.endpointFactor_read f a b S input h
  · intro i
    have he := B.endpointMetadata_read S input i (0 : Fin 2)
    change E.contents input E.depth (i.val * 2) =
      (if i.val < degrees.length then decide (0 = 0 ∨ (degrees.getD i.val 0) % 2 = 1) else
        false) at he
    change E.contents input E.depth (2 * i.val) = _
    rw [show 2 * i.val = i.val * 2 from Nat.mul_comm _ _, he]
    by_cases hi : i.val < degrees.length
    · rw [ite_eq_left hi, decide_eq_true hi]
      rfl
    · rw [ite_eq_right hi, decide_eq_false hi]

/-- The branch selects its two nonzero degrees and uses only the previous projection sign row. -/
theorem schedule_endpointEval {R : Type*} [CommRing R] (f : R →+* ℝ) (a b : SymbolicSturmRow R)
    (ha : f a.denominator ≠ 0) (hb : f b.denominator ≠ 0)
    (B : SturmProjectionBranch) (S : LayerSchedule) (input : Fin S.literalCount → Bool)
    (h : SturmEndpointSignReads f a b B.leftDegree B.rightDegree B.capacity B.columns
      (S.contents input S.depth) B.base)
    (hCapLeft : (a.specialize f).natDegree < B.capacity) (hCapRight : (b.specialize f).natDegree
      < B.capacity)
    (hm : B.leftDegree < B.capacity) (hn : B.rightDegree < B.capacity) (i : Fin B.capacity) :
    let p := a.specialize f
    let r := b.specialize f
    (B.schedule S).circuit.eval input i =
      if p ≠ 0 ∧ p.natDegree = B.leftDegree ∧ r ≠ 0 ∧ r.natDegree = B.rightDegree then
        modularBit (SymbolicSturmRow.endpointDifference (evaluationSign ∘ f) a b p.natDegree
          r.natDegree
          (sturmDegreeList p r) (decide (r = 0)) : ZMod (2 ^ B.capacity)) i
      else false := by
  classical
  intro p r
  let E := B.endpointFrame S
  let degreeFlags := B.pivotFlags S input
  let d := sturmRankDegrees degreeFlags
  let left := SignType.sign (f (a.coefficientSign B.leftDegree))
  let right := SignType.sign (f (b.coefficientSign B.rightDegree))
  let factor := B.localFactorValue f a b d
  let ok := E.contents input E.depth (B.endpointGuard S false) &&
    E.contents input E.depth (B.endpointGuard S true)
  have hReg : SturmEndpointRegisterReads (q := B.q) (B.endpointRegisters S) (E.contents
    input E.depth)
      d left right factor := B.endpointRegisters_read f a b S input h
  have hGuard : ok = true ↔ p ≠ 0 ∧ p.natDegree = B.leftDegree ∧ r ≠ 0 ∧ r.natDegree
    = B.rightDegree := by
    unfold ok
    rw [Bool.and_eq_true, B.endpointGuard_read, B.endpointGuard_read]
    exact and_congr (B.degreeFrame_spec f a b ha hb S input h hCapLeft hCapRight hm hn false)
      (B.degreeFrame_spec f a b ha hb S input h hCapLeft hCapRight hm hn true) |>.trans
      (by
        simp only [Bool.false_eq_true, ite_false, ite_true, and_assoc]
        rfl)
  have he := sturmGuardedEndpointWord_eval (S := E) (B.endpointRegisters S) (B.endpointGuard
    S false)
    (B.endpointGuard S true) input d left right factor (fun _ => hReg) i
  unfold schedule
  refine he.trans ?_
  by_cases hOk : ok = true
  · obtain ⟨_, hM, hR, hN⟩ := hGuard.mp hOk
    have hd := B.pivotFlags_spec f a b ha hb S input h hCapLeft hM.symm hN.symm
    have hFit : d.length ≤ B.capacity := by
      unfold d
      rw [sturmRankDegrees, List.length_map, stableIndices]
      exact (List.length_filter_le _ _).trans_eq List.length_ofFn
    let expected := fun j => SignType.sign (f (a.localLeadingTest b B.leftDegree B.rightDegree d j))
    have hFactor (j : ℕ) (hj : j + 2 < d.length) : factor j = expected j := by
      simp only [factor, localFactorValue, ite_eq_left hj, expected]
    rw [ite_eq_left hOk, ite_eq_left (hGuard.mp hOk),
      sturmEndpointFeed_factor_congr d left right true factor expected hFactor,
      sturmEndpointFeed_factor_congr d left right false factor expected hFactor]
    have hNeg := sturmEndpointFeed_variation f a b B.leftDegree B.rightDegree d true hFit
    have hPos := sturmEndpointFeed_variation f a b B.leftDegree B.rightDegree d false hFit
    dsimp only at hNeg hPos
    rw [hNeg, hPos, SymbolicSturmRow.endpointDifference, decide_eq_false hR]
    simp only [Bool.false_eq_true, ite_false, d, degreeFlags, hd, ← hM, ← hN]
    rfl
  · rw [ite_eq_right hOk, ite_eq_right (fun hPass => hOk (hGuard.mpr hPass))]

end SturmProjectionBranch

end RelativizedClasses
