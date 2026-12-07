import SchubertSandwich.Paper.ConditionalShiftRecord
import SchubertSandwich.Paper.ConditionalShiftLocatedWords
import SchubertSandwich.Paper.ConditionalShiftCertificateEquiv
import SchubertSandwich.Paper.RationalTargetFP
import SchubertSandwich.Paper.CubeGeometry

/-! # Polynomial-time testing of a shifted certificate -/

noncomputable section

namespace Sandwich

open Complexity Encodings LinearProgramming CompactIncidence CubeCovers

attribute [local irreducible] inputDimension shiftedCubeAffineNum shiftedCubeAffineDen

variable (z : List Bool) (p : ℕ) (target bits : List Bool)

local notation "n" => inputDimension z
local notation "d" => coordinateDimension n
local notation "s" => shiftedGridBits d
local notation "m" => shiftedGridCount d
local notation "k" => fixedFieldValue s bits 0
local notation "R" => shiftedCubeRecord z p target bits
local notation "Q" => shiftedCubeFromWitness d p bits
local notation "a" => shiftedAffineSolution (ShiftedCubeIndex.center Q)
  (RationalTargetRecord.data R) (RationalTargetRecord.target R)
local notation "N" => shiftedCubeAffineNum z p target bits
local notation "D" => shiftedCubeAffineDen z p target bits
local notation "h" => targetRadix p
local notation "ρ" => shiftedGridMargin h m

/-- The computed center and strict affine tests with the additional face margin. -/
def shiftedCubeLowerTest : Prop :=
  (R).Retained ∧ (R).Pass ∧ (R).Core ∧ ∀ i < d, shiftedLocateMargin 3 p s k (N i) D

private theorem shiftedSolution_inside (hp : (R).Pass) (hc : (R).Core) : (Q).Inside 0 a := by
  have hg := (R).pass_iff.mp hp
  have he := ((R).core_iff hg).mp hc
  have hi := (inverseSets_spec n p (R).data hg (R).target).1.mp he
  rw [dyadicCubeSide_cast_targetRadix] at hi
  have hnonneg : 0 ≤ 2 * (‖(R).data.realInverse‖ * dyadicCubeError n p) := by positivity
  apply ((Q).inside_iff_norm (half_pos (targetRadix_pos p)) a).mpr
  dsimp only [shiftedAffineSolution]
  rw [add_sub_cancel_left, sub_zero]
  exact hi.trans_le (sub_le_self _ hnonneg)

private theorem shiftedMargin_iff (hp : (R).Pass) (hc : (R).Core) :
    (∀ i < d, shiftedLocateMargin 3 p s k (N i) D) ↔ (Q).Inside (3 * ρ) a := by
  rw [Nat.forall_lt_iff_fin]
  unfold ShiftedCubeIndex.Inside
  apply forall_congr'
  intro i
  have hD := shiftedCubeAffineDen_pos z p target bits
  have hs : (Q).shift.val = k := rfl
  have hi : shiftedLocateIndex p s k (N i) D = ((Q).intervals i).val := by
    rw [shiftedLocateIndex_eq p s k _ hD, shiftedCubeAffine_eq z p target bits hp i, ← hs]
    apply (shiftedIntervalIndex_eq_iff (targetRadix_pos p) m (Q).shift.val (a i) _).mpr
    have hinside := shiftedSolution_inside z p target bits hp hc i
    simpa only [shiftedIntervalInterior, add_zero, sub_zero] using
      And.intro (le_of_lt hinside.1) hinside.2
  rw [shiftedLocateMargin_iff 3 p s k _ hD, shiftedCubeAffine_eq z p target bits hp i, hi, ← hs]
  rfl

/-- The numeric predicate implements retention, the inverse test, the inner set
and the strict distance from every cube face using the same affine solution. -/
theorem shiftedCubeLowerTest_iff :
    shiftedCubeLowerTest z p target bits ↔
      ShiftCertifyingCube p (Q).center (R).data (R).target := by
  have hρ : 0 ≤ ρ := div_nonneg (targetRadix_pos p).le (by positivity)
  have h4 : 4 * ρ < h / 2 := shiftedGridMargin_four_lt_half
  have h3 : 3 * ρ < h / 2 := by linarith only [h4, hρ]
  constructor
  · rintro ⟨hr, hp, hc, hm⟩
    have hgood := (R).pass_iff.mp hp
    refine ⟨(R).retained_iff.mp hr, hgood, ((R).core_iff hgood).mp hc, ?_⟩
    exact ((Q).inside_iff_norm h3 a).mp ((shiftedMargin_iff z p target bits hp hc).mp hm)
  · rintro ⟨hr, hp, hc, hm⟩
    have hpass := (R).pass_iff.mpr hp
    have hcore := ((R).core_iff hp).mpr hc
    exact ⟨(R).retained_iff.mpr hr, hpass, hcore,
      (shiftedMargin_iff z p target bits hpass hcore).mpr (((Q).inside_iff_norm h3 a).mpr hm)⟩

/-- Fraction-free elimination, exact margins and the shared dyadic evaluator
check a proposed shifted certificate in polynomial time. -/
theorem shiftedCubeLowerTest_fpPred {Z T B : List Bool → List Bool} {P : List Bool → ℕ}
    (hZ : Z ∈ FP) (hT : T ∈ FP) (hB : B ∈ FP) (hP : UnaryFn P) :
    FPPred fun x => shiftedCubeLowerTest (Z x) (P x) (T x) (B x) := by
  let F x := shiftedCubeRecord (Z x) (P x) (T x) (B x)
  have hd := coordinateDimension_unary (inputDimension_unary hZ)
  have hc := shiftedCubeRecord_centerFP (T := T) hZ hP hB
  have hRet := RationalTargetRecord.retained_fpPred (X := F) hZ hP hc hT
  have hPass := RationalTargetRecord.pass_fpPred (X := F) hZ hP hc hT
  have hCore := RationalTargetRecord.core_fpPred (X := F) hZ hP hc hT
  have hs := shiftedGridBits_unary hd
  have hk := shiftedCubeWitnessShift_unary hd hB
  obtain ⟨hN, hD, hNf, hDf⟩ := shiftedCubeAffine_words (mem_FP_comp pairFst_mem_FP hZ)
    (mem_FP_comp pairFst_mem_FP hT) (mem_FP_comp pairFst_mem_FP hB) hP.lift UnaryFn.index
  have hPos := fun y => shiftedCubeAffineDen_pos (Z (pairFst y)) (P (pairFst y))
    (T (pairFst y)) (B (pairFst y))
  have hK := fun y => fixedFieldValue_lt (shiftedGridBits (coordinateDimension
    (inputDimension (Z (pairFst y))))) (B (pairFst y)) 0
  have hM := (shiftedLocate_words hN hD hP.lift hs.lift hk.lift hNf hDf hPos hK
    (q := 3) (by decide)).2.2.1
  have hAll := FPPred.forall_lt hd hM
  exact (hRet.and (hPass.and (hCore.and hAll))).of_iff fun x => by
    simp only [shiftedCubeLowerTest, F, pairFst_pair, pairSnd_pair, List.length_replicate,
      Function.comp_apply]

end Sandwich
