import SchubertSandwich.Paper.RationalTargetMembership
import SchubertSandwich.Paper.RationalTargetFP

/-! # The lower and upper witness tests on rational targets -/

noncomputable section

namespace Sandwich

open Complexity Encodings LinearProgramming

attribute [local irreducible] inputDimension cubeCenterCoefficientData cubeCenterCoordinateNumerator
  cubeCenterMarkerNumerator cubeCenterWorkingWidth fixedFields centerScale

/-- Decode the instance, unary mesh exponent, cube fields, and rational target. -/
def rationalWitnessData (code : List Bool) : RationalTargetRecord :=
  RationalTargetRecord.onGrid (pairFst code) (pairFst (pairSnd code)).length
    (pairFst (pairSnd (pairSnd code))) (pairFst (pairSnd (pairSnd (pairSnd code))))

/-- An ordinary witness uses the same center data as its discrepancy record. -/
theorem rationalWitnessData_data (code : List Bool) :
    let x := rationalWitnessData code
    x.data = cubeCenterCoefficientData x.instanceCode x.exponent x.index := by
  intro x
  change CubeCovers.RationalAffineData.ofIntegerData x.scale
    (fun i j : Fin x.dim => cubeCenterCoordinateNumerator x.instanceCode x.exponent x.index
      (j.val + 1) i.val)
    (fun i : Fin x.dim => cubeCenterCoordinateNumerator x.instanceCode x.exponent x.index 0 i.val)
    (cubeCenterMarkerNumerator x.instanceCode x.exponent x.index) = _
  symm
  simpa only [RationalTargetRecord.scale, centerScale, centerScaleExponent, one_mul] using
    cubeCenterData_integer_rescale x.instanceCode x.exponent x.index 1 one_ne_zero

private def slotCode (code : List Bool) : List Bool :=
  pairSnd (pairSnd (pairSnd (pairSnd code)))

/-- The signed comparisons only need the candidate slot as an unsigned integer. -/
def rationalWitnessSlot (code : List Bool) : ℕ :=
  fixedFieldValue (slotCode code).length (slotCode code) 0

private theorem inputInstance_mem_FP :
    (fun y => (rationalWitnessData y).instanceCode) ∈ FP := pairFst_mem_FP

private theorem inputExponent_unary :
    UnaryFn fun y => (rationalWitnessData y).exponent :=
  UnaryFn.length (mem_FP_comp pairSnd_mem_FP pairFst_mem_FP)

private theorem inputCube_mem_FP :
    (fun y => (rationalWitnessData y).cubeCode) ∈ FP :=
  mem_FP_comp (mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP) pairFst_mem_FP

private theorem inputTarget_mem_FP :
    (fun y => (rationalWitnessData y).targetCode) ∈ FP :=
  mem_FP_comp (mem_FP_comp (mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP) pairSnd_mem_FP)
    pairFst_mem_FP

private theorem slotCode_mem_FP : slotCode ∈ FP :=
  mem_FP_comp (mem_FP_comp (mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP) pairSnd_mem_FP)
    pairSnd_mem_FP

/-- The rank convention and the prescribed lengths of the two witness fields. -/
def RationalWitnessWellFormed (code : List Bool) : Prop :=
  let x := rationalWitnessData code
  2 ≤ x.rank ∧ x.cubeCode.length = x.dim * x.exponent ∧
    (slotCode code).length = slotBits x.rank

private theorem wellFormed_fpPred : FPPred RationalWitnessWellFormed := by
  have hr := inputDimension_unary inputInstance_mem_FP
  have hd := RationalTargetRecord.dim_unary inputInstance_mem_FP
  exact (FPPred.le (UnaryFn.const 2) hr).and
    ((FPPred.eq (UnaryFn.length inputCube_mem_FP) (hd.mul inputExponent_unary)).and
      (FPPred.eq (UnaryFn.length slotCode_mem_FP) (slotBits_unary hr)))

private def slotWidth (code : List Bool) : ℕ :=
  (slotCode code).length + slotBits (rationalWitnessData code).rank + 3

private theorem slotWidth_unary : UnaryFn slotWidth :=
  (((UnaryFn.length slotCode_mem_FP).add
    (slotBits_unary (inputDimension_unary inputInstance_mem_FP))).add (UnaryFn.const 3))

private theorem slot_wordFn : WordFn slotWidth fun y => (rationalWitnessSlot y : ℤ) :=
  fixedFieldValue_wordFn (UnaryFn.length slotCode_mem_FP) slotWidth_unary (UnaryFn.const 0)
    slotCode_mem_FP (fun y => by unfold slotWidth; omega)

private theorem slot_bound (y : List Bool) :
    |(rationalWitnessSlot y : ℤ)| ≤ (2 : ℤ) ^ (slotCode y).length := by
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast (fixedFieldValue_lt (slotCode y).length (slotCode y) 0).le

private theorem slotZero_fpPred : FPPred fun y => rationalWitnessSlot y = 0 := by
  apply (FPPred.eq_of_wordFn slot_wordFn (WordFn.zero slotWidth_unary) fun y => by
    rw [sub_zero]
    apply fits_of_abs_le_two_pow (slot_bound y)
    unfold slotWidth
    omega).of_iff
  intro y
  exact Int.natCast_eq_zero

private theorem slotGuard_fpPred : FPPred fun y =>
    rationalWitnessSlot y < coefficientCap (rationalWitnessData y).rank := by
  have hcap := coefficientCap_wordFn (inputDimension_unary inputInstance_mem_FP) slotWidth_unary
  apply (FPPred.lt_of_wordFn slot_wordFn hcap fun y => by
    have hc : |(coefficientCap (rationalWitnessData y).rank : ℤ)| ≤
        (2 : ℤ) ^ slotBits (rationalWitnessData y).rank := by
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast coefficientCap_le_two_pow_slotBits (rationalWitnessData y).rank
    apply fits_of_abs_le_two_pow (abs_sub_le_two_pow (slot_bound y) hc)
    unfold slotWidth
    omega).of_iff
  intro y
  norm_cast

/-- A lower witness has slot zero and satisfies retention, conditioning, and the strict test. -/
def RationalLowerWitness (code : List Bool) : Prop :=
  let x := rationalWitnessData code
  RationalWitnessWellFormed code ∧ x.Retained ∧
    rationalWitnessSlot code = 0 ∧ x.Pass ∧ x.Core

/-- The upper predicate uses the inverse test to choose the enclosure and slot guard. -/
def RationalUpperWitness (code : List Bool) : Prop :=
  let x := rationalWitnessData code
  RationalWitnessWellFormed code ∧ x.Retained ∧
    ((rationalWitnessSlot code = 0 ∧ x.Pass ∧ x.InverseOuter) ∨
      (rationalWitnessSlot code < coefficientCap x.rank ∧ ¬ x.Pass ∧ x.SlabOuter))

/-- Both rational-target tests are deterministic polynomial-time predicates. -/
theorem rationalWitness_fpPred : FPPred RationalLowerWitness ∧ FPPred RationalUpperWitness := by
  have hCenter : RationalTargetRecord.CenterFP rationalWitnessData :=
    RationalTargetRecord.onGrid_centerFP inputInstance_mem_FP inputExponent_unary inputCube_mem_FP
  have hR := RationalTargetRecord.retained_fpPred inputInstance_mem_FP inputExponent_unary
    hCenter inputTarget_mem_FP
  have hP := RationalTargetRecord.pass_fpPred inputInstance_mem_FP inputExponent_unary
    hCenter inputTarget_mem_FP
  have hC := RationalTargetRecord.core_fpPred inputInstance_mem_FP inputExponent_unary
    hCenter inputTarget_mem_FP
  have hI := RationalTargetRecord.inverseOuter_fpPred inputInstance_mem_FP inputExponent_unary
    hCenter inputTarget_mem_FP
  have hS := RationalTargetRecord.slabOuter_fpPred inputInstance_mem_FP inputExponent_unary
    hCenter inputTarget_mem_FP
  exact ⟨wellFormed_fpPred.and (hR.and (slotZero_fpPred.and (hP.and hC))),
    wellFormed_fpPred.and (hR.and
      ((slotZero_fpPred.and (hP.and hI)).or (slotGuard_fpPred.and (hP.not.and hS))))⟩

/-- The lower rational algorithm decides exactly the strict lower witness test. -/
theorem rationalLowerWitness_iff (code : List Bool) (h : RationalWitnessWellFormed code) :
    let x := rationalWitnessData code
    RationalLowerWitness code ↔ x.data.marker ≤ 1 ∧ rationalWitnessSlot code = 0 ∧
      dyadicCubeGood x.exponent x.data ∧ x.target ∈ dyadicCubeInner x.exponent x.data := by
  dsimp only
  let x := rationalWitnessData code
  change (_ ∧ x.Retained ∧ _ ∧ x.Pass ∧ x.Core) ↔ _
  simp only [h, true_and, x.retained_iff, x.pass_iff]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  exact and_congr_right x.core_iff

/-- The upper rational algorithm decides exactly the closed upper witness test. -/
theorem rationalUpperWitness_iff (code : List Bool) (h : RationalWitnessWellFormed code) :
    let x := rationalWitnessData code
    RationalUpperWitness code ↔ x.data.marker ≤ 1 ∧
      (rationalWitnessSlot code = 0 ∨ ¬ dyadicCubeGood x.exponent x.data) ∧
      rationalWitnessSlot code < coefficientCap x.rank ∧
      x.target ∈ dyadicCubeOuter x.exponent x.data := by
  dsimp only
  let x := rationalWitnessData code
  change (RationalWitnessWellFormed code ∧ x.Retained ∧ _) ↔ _
  simp only [h, true_and, x.retained_iff]
  apply and_congr_right
  intro _
  change ((rationalWitnessSlot code = 0 ∧ x.Pass ∧ x.InverseOuter) ∨
      (rationalWitnessSlot code < coefficientCap x.rank ∧ ¬x.Pass ∧ x.SlabOuter)) ↔
    (rationalWitnessSlot code = 0 ∨ ¬dyadicCubeGood x.exponent x.data) ∧
      rationalWitnessSlot code < coefficientCap x.rank ∧
      x.target ∈ dyadicCubeOuter x.exponent x.data
  have hd : 0 < x.dim := by
    have hr : 2 ≤ x.rank := h.1
    have hn : 0 < x.rank := by omega
    exact Nat.mul_pos (by decide) (Nat.mul_pos hn hn)
  have hcap : 0 < coefficientCap x.rank := pow_pos hd _
  by_cases hp : dyadicCubeGood x.exponent x.data
  · have hpass := x.pass_iff.mpr hp
    simp [hpass, hp]
    rw [x.inverseOuter_iff hp]
    intro hz
    have hslot : rationalWitnessSlot code < coefficientCap x.rank := by
      simpa only [hz] using hcap
    simp only [hslot, true_and]
  · have hfail := mt x.pass_iff.mp hp
    simp [hfail, hp]
    rw [x.slabOuter_iff hd hp]
    intro _
    rfl

end Sandwich
