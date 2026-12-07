import SchubertSandwich.Paper.ConditionalShiftTest

/-! # The polynomial-time search step for an earlier certificate -/

noncomputable section

namespace Sandwich

open Complexity Encodings LinearProgramming CompactIncidence

attribute [local irreducible] inputDimension shiftedCubeAffineNum shiftedCubeAffineDen

/-- Clamp a proposed shift so that the locator is defined on every input. -/
private def earlierShift (d : ℕ) (bits : List Bool) (k : ℕ) : ℕ :=
  min k (fixedFieldValue (shiftedGridBits d) bits 0)

section Location

variable (z : List Bool) (p : ℕ) (target bits : List Bool)

local notation "n" => inputDimension z
local notation "d" => coordinateDimension n
local notation "s" => shiftedGridBits d
local notation "m" => shiftedGridCount d
local notation "N" => shiftedCubeAffineNum z p target bits
local notation "D" => shiftedCubeAffineDen z p target bits
local notation "R" => shiftedCubeRecord z p target bits
local notation "Q" => shiftedCubeFromWitness d p bits
local notation "a" => shiftedAffineSolution (ShiftedCubeIndex.center Q)
  (RationalTargetRecord.data R) (RationalTargetRecord.target R)
local notation "ρ" => shiftedGridMargin (targetRadix p) m

private def earlierIndex (k i : ℕ) : ℤ :=
  shiftedLocateIndex p s (earlierShift d bits k) (N i) D

private def earlierRadialsFit (k : ℕ) : Prop :=
  ∀ i < d, i < n * (n - 1) →
    shiftedLocatedRadialFits p s (earlierShift d bits k) (earlierIndex z p target bits k i)

private def earlierMargin (k : ℕ) : Prop :=
  ∀ i < d, shiftedLocateMargin 1 p s (earlierShift d bits k) (N i) D

/-- The candidate cube at the earlier shift, with its interval indices reduced modulo the mesh. -/
def shiftedEarlierWitness (k : ℕ) : List Bool :=
  shiftedCubeWitnessOfFields d p (earlierShift d bits k) fun i =>
    ((shiftedIndexMod p (earlierIndex z p target bits k i)).val : ℤ)

/-- The earlier candidate has valid radial intervals, passes the one-margin location test,
and is itself a lower certificate. -/
def shiftedEarlierTest (k : ℕ) : Prop :=
  (earlierRadialsFit z p target bits k ∧ earlierMargin z p target bits k) ∧
    shiftedCubeLowerTest z p target (shiftedEarlierWitness z p target bits k)

private theorem earlierShift_eq (k : Fin m) (hk : k.val < (Q).shift.val) :
    earlierShift d bits k.val = k.val := by
  change k.val < fixedFieldValue s bits 0 at hk
  exact min_eq_left hk.le

private theorem earlierIndex_eq (k : Fin m) (hk : k.val < (Q).shift.val) (hpass : (R).Pass)
    (i : Fin d) :
    earlierIndex z p target bits k.val i.val =
      shiftedIntervalIndex (targetRadix p) m k.val (a i) := by
  simp only [earlierIndex, earlierShift_eq z p bits k hk,
    shiftedLocateIndex_eq p s k.val (N i) (shiftedCubeAffineDen_pos z p target bits),
    shiftedCubeAffine_eq z p target bits hpass i, shiftedGridCount]

/-- At a genuine earlier shift, the serialized intervals are exactly those located from
the affine solution of the proposed certificate. -/
theorem shiftedEarlierWitness_eq (k : Fin m) (hk : k.val < (Q).shift.val) (hpass : (R).Pass) :
    shiftedEarlierWitness z p target bits k.val = (shiftedCubeAt p k a).witnessCode := by
  rw [shiftedEarlierWitness, earlierShift_eq z p bits k hk]
  symm
  apply (shiftedCubeAt p k a).witnessCode_eq_ofFields
  intro i
  rw [earlierIndex_eq z p target bits k hk hpass i]
  rfl

/-- The earlier test implements the geometric one-margin location and certification
of exactly the cube located from the current affine solution. -/
theorem shiftedEarlierTest_iff (k : Fin m) (hk : k.val < (Q).shift.val) (hpass : (R).Pass) :
    shiftedEarlierTest z p target bits k.val ↔
      ShiftedEarlierLocation (p := p) k (n * (n - 1)) ρ a ∧
        shiftedCubeLowerTest z p target (shiftedCubeAt p k a).witnessCode := by
  have hRadials : earlierRadialsFit z p target bits k.val ↔
      ShiftedRawRadialsFit (p := p) k (n * (n - 1)) a := by
    rw [earlierRadialsFit, Nat.forall_lt_iff_fin, ShiftedRawRadialsFit]
    apply forall_congr'
    intro i
    rw [earlierShift_eq z p bits k hk, earlierIndex_eq z p target bits k hk hpass i,
      shiftedLocatedRadialFits_iff p s k]
    rfl
  have hMargin : earlierMargin z p target bits k.val ↔
      (shiftedCubeAt p k a).Inside ρ (shiftedCubeAtLift p k a) := by
    rw [earlierMargin, Nat.forall_lt_iff_fin, shiftedCubeAt_inside_iff]
    apply forall_congr'
    intro i
    have hpos := shiftedCubeAffineDen_pos z p target bits
    simp only [earlierShift_eq z p bits k hk, shiftedLocateMargin_iff 1 p s k.val (N i) hpos,
      shiftedLocateIndex_eq p s k.val (N i) hpos, shiftedCubeAffine_eq z p target bits hpass i,
      Nat.cast_one, one_mul, shiftedGridCount]
  rw [shiftedEarlierTest, hRadials, hMargin, ShiftedEarlierLocation,
    shiftedEarlierWitness_eq z p target bits k hk hpass]

end Location

section Complexity

variable {Z T B : List Bool → List Bool} {P K : List Bool → ℕ}

local notation "dim" => fun x => coordinateDimension (inputDimension (Z x))
local notation "J" => fun y => earlierIndex (Z (pairFst y)) (P (pairFst y))
  (T (pairFst y)) (B (pairFst y)) (K (pairFst y)) (List.length (pairSnd y))

private theorem earlierLocation_words
    (hZ : Z ∈ FP) (hT : T ∈ FP) (hB : B ∈ FP) (hP : UnaryFn P) (hK : UnaryFn K) :
    WordFn (fun y => P (pairFst y))
      (fun y => ((shiftedIndexMod (P (pairFst y)) (J y)).val : ℤ)) ∧
      FPPred (fun x => earlierRadialsFit (Z x) (P x) (T x) (B x) (K x)) ∧
      FPPred (fun x => earlierMargin (Z x) (P x) (T x) (B x) (K x)) := by
  have hn := inputDimension_unary hZ
  have hd := coordinateDimension_unary hn
  have hs := shiftedGridBits_unary hd
  have hk : UnaryFn (fun x => earlierShift (dim x) (B x) (K x)) :=
    hK.min (shiftedCubeWitnessShift_unary hd hB)
  obtain ⟨hN, hD, hNfit, hDfit⟩ := shiftedCubeAffine_words (mem_FP_comp pairFst_mem_FP hZ)
    (mem_FP_comp pairFst_mem_FP hT) (mem_FP_comp pairFst_mem_FP hB) hP.lift UnaryFn.index
  have hPos := fun y => shiftedCubeAffineDen_pos (Z (pairFst y)) (P (pairFst y))
    (T (pairFst y)) (B (pairFst y))
  have hShift (y : List Bool) :
      earlierShift (dim (pairFst y)) (B (pairFst y)) (K (pairFst y)) <
        2 ^ shiftedGridBits (dim (pairFst y)) :=
    (min_le_right _ _).trans_lt (fixedFieldValue_lt _ _ _)
  obtain ⟨_, hNormalized, hMargin, hRadial⟩ :=
    shiftedLocate_words hN hD hP.lift hs.lift hk.lift hNfit hDfit hPos hShift
      (q := 1) (by decide)
  have hr := hn.mul (hn.sub (UnaryFn.const 1))
  have hRadialAll := FPPred.forall_lt hd ((FPPred.lt UnaryFn.index hr.lift).not.or hRadial)
  have hMarginAll := FPPred.forall_lt hd hMargin
  refine ⟨hNormalized.narrow hP.lift (fun y => by unfold shiftedLocateWidth; omega),
    hRadialAll.of_iff fun x => ?_, hMarginAll.of_iff fun x => ?_⟩
  · simp only [pairFst_pair, pairSnd_pair, List.length_replicate, Function.comp_apply,
      earlierRadialsFit, earlierIndex, ← imp_iff_not_or]
  · simp only [pairFst_pair, pairSnd_pair, List.length_replicate, Function.comp_apply,
      earlierMargin]

/-- Locate the candidate and serialize its normalized intervals in polynomial time. -/
theorem shiftedEarlierWitness_mem_FP
    (hZ : Z ∈ FP) (hT : T ∈ FP) (hB : B ∈ FP) (hP : UnaryFn P) (hK : UnaryFn K) :
    (fun x => shiftedEarlierWitness (Z x) (P x) (T x) (B x) (K x)) ∈ FP := by
  have hd := coordinateDimension_unary (inputDimension_unary hZ)
  have hk := hK.min (shiftedCubeWitnessShift_unary hd hB)
  exact shiftedCubeWitnessOfFields_mem_FP hd hk (earlierLocation_words hZ hT hB hP hK).1

/-- The location and lower tests for one earlier shift are polynomial time. -/
theorem shiftedEarlierTest_fpPred
    (hZ : Z ∈ FP) (hT : T ∈ FP) (hB : B ∈ FP) (hP : UnaryFn P) (hK : UnaryFn K) :
    FPPred (fun x => shiftedEarlierTest (Z x) (P x) (T x) (B x) (K x)) := by
  obtain ⟨_, hr, hm⟩ := earlierLocation_words hZ hT hB hP hK
  exact (hr.and hm).and
    (shiftedCubeLowerTest_fpPred hZ hT (shiftedEarlierWitness_mem_FP hZ hT hB hP hK) hP)

end Complexity

end Sandwich
