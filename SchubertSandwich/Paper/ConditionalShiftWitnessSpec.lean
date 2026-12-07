import SchubertSandwich.Paper.ConditionalShiftVerifier
import SchubertSandwich.Paper.DyadicCenterAccuracy

/-! # Correctness of the executable shifted verifier -/

noncomputable section

namespace Sandwich

open Complexity Encodings CompactIncidence CubeCovers RelativizedClasses

attribute [local irreducible] inputDimension inputPermutation

section Correctness

variable (z : List Bool) (hz : ValidPermutationTriple z) (hb : inputIsBalanced z)

local notation "n" => inputDimension z
local notation "d" => coordinateDimension n
local notation "u" => inputPermutation 0 z hz
local notation "v" => inputPermutation 1 z hz
local notation "w" => inputPermutation 2 z hz
local notation "bal" => Iff.mp (inputIsBalanced_iff z hz) hb

variable (p : TargetDyadicPair (coordinateDimension (inputDimension z)))

local notation "mesh" => shiftedMeshExponent d p.radius
local notation "T" => shiftedRationalTarget d p.code
local notation "m" => shiftedGridCount d
local notation "QIndex" => ShiftedCubeIndex d mesh m
local notation "ρ" => shiftedGridMargin (targetRadix mesh) m

/-- The canonical words accepted by the algorithm correspond to the positive preimages. -/
def shiftedTargetWitnessEquiv (hn : 2 ≤ n) (ht : p.center ∈ targetBox n)
    (hτ : 0 < p.radius) (hτ₁ : p.radius ≤ 1)
    (havoid : ¬ NearPolarExceptional u v w bal p.radius p.center) :
    {bits : List Bool // shiftedTargetVerifier (pair (pair z p.code) bits)} ≃
      evImDistanceFiber u v w p.center := by
  let R (Q : QIndex) := shiftedCubeRecord z mesh T Q.witnessCode
  let data (Q : QIndex) := (R Q).data
  let aff (Q : QIndex) := shiftedAffineSolution Q.center (data Q) p.center
  have hd : 0 < d := coordinateDimension_pos (by omega)
  have readMesh := shiftedMeshExponent_read hd p hτ
  have readTarget (Q : QIndex) : (R Q).target = p.center := shiftedRationalTarget_point p
  have accurate (Q : QIndex) : (data Q).Approximates (schubertCoords u v w bal)
      (schubertBranchMarker u v w bal) Q.center (dyadicCubeEvalError mesh) := by
    let nums (i : Fin d) : ℤ := shiftedCubeCenterNumerator d mesh Q.witnessCode i.val
    have he (i : Fin d) :
        (nums i : ℝ) / (2 : ℝ) ^ shiftedCubeCenterExponent d mesh = Q.center i := by
      simpa only [nums, Int.cast_natCast, shiftedCubeFromWitness_code] using
        shiftedCubeCenterNumerator_spec d mesh Q.witnessCode i
    rw [show Q.center = _ from (funext he).symm]
    exact dyadicCenterData_accurate z hz hb (by omega) mesh (shiftedCubeCenterExponent d mesh) nums
  have checkLower (Q : QIndex) : shiftedCubeLowerTest z mesh T Q.witnessCode ↔
      ShiftCertifyingCube mesh Q.center (data Q) p.center := by
    rw [shiftedCubeLowerTest_iff, shiftedCubeFromWitness_code, readTarget Q]
  have checkEarlier (Q : QIndex) (k : Fin m) (hk : k.val < Q.shift.val) (hpass : (R Q).Pass) :
      shiftedEarlierTest z mesh T Q.witnessCode k.val ↔
        ShiftedEarlierLocation (p := mesh) k (n * (n - 1)) ρ (aff Q) ∧
          ShiftedCubeCertified data p.center (shiftedCubeAt mesh k (aff Q)) := by
    have hk' : k.val < (shiftedCubeFromWitness d mesh Q.witnessCode).shift.val := by
      rwa [shiftedCubeFromWitness_code]
    have he := shiftedEarlierTest_iff z mesh T Q.witnessCode k hk' hpass
    rw [shiftedCubeFromWitness_code, readTarget Q] at he
    rw [he, checkLower]
    constructor
    · rintro ⟨hloc, htest⟩
      have hr := (shiftedCubeAt_radial_of_fit k (aff Q) hloc.1).1
      exact ⟨hloc, hr, htest⟩
    · rintro ⟨hloc, _, htest⟩
      exact ⟨hloc, htest⟩
  have check (Q : QIndex) : shiftedTargetVerifier (pair (pair z p.code) Q.witnessCode) ↔
      ShiftedCubeCertified data p.center Q ∧ ¬ ShiftedEarlierCertificate data p.center Q := by
    have hs : fixedFieldValue (shiftedGridBits d) Q.witnessCode 0 = Q.shift.val := by
      exact congrArg (fun Q : QIndex => Q.shift.val) (shiftedCubeFromWitness_code Q)
    simp only [shiftedTargetVerifier, pairFst_pair, pairSnd_pair, hz, hb, hn, true_and]
    rw [readMesh, shiftedCubeWitnessValid_iff, shiftedCubeFromWitness_code, hs]
    simp only [ShiftedCubeIndex.length_witnessCode, true_and]
    constructor
    · rintro ⟨hfit, htest, hsweep⟩
      refine ⟨⟨hfit, (checkLower Q).mp htest⟩, ?_⟩
      rintro ⟨k, hk, hloc, hcert⟩
      exact hsweep k.val hk ((checkEarlier Q k hk htest.2.1).mpr ⟨hloc, hcert⟩)
    · rintro ⟨⟨hfit, hcert⟩, hFirst⟩
      have htest := (checkLower Q).mpr hcert
      refine ⟨hfit, htest, fun k hk h => ?_⟩
      let j : Fin m := ⟨k, hk.trans Q.shift.isLt⟩
      obtain ⟨hloc, he⟩ := (checkEarlier Q j hk htest.2.1).mp h
      exact hFirst ⟨j, hk, hloc, he⟩
  let W := {bits : List Bool // shiftedTargetVerifier (pair (pair z p.code) bits)}
  let C := {Q // ShiftedCubeCertified data p.center Q ∧ ¬ ShiftedEarlierCertificate data p.center Q}
  have codeRoundtrip (a : W) : (shiftedCubeFromWitness d mesh a.val).witnessCode = a.val := by
    apply shiftedCubeWitness_code_decode
    have hl := shiftedTargetVerifier_length a.property
    simpa only [shiftedTargetVerifierLength, pairFst_pair, pairSnd_pair, readMesh] using hl
  let e : W ≃ C :=
    { toFun := fun a =>
        ⟨shiftedCubeFromWitness d mesh a.val, (check _).mp (by
          rw [codeRoundtrip a]
          exact a.property)⟩
      invFun := fun Q => ⟨Q.val.witnessCode, (check _).mpr Q.property⟩
      left_inv := fun a => Subtype.ext (codeRoundtrip a)
      right_inv := fun Q => Subtype.ext (shiftedCubeFromWitness_code Q.val) }
  exact e.trans (shiftedCertificatesEquiv u v w bal hn hτ hτ₁
    (shiftedMeshExponent_spec hd p hτ).1 ht havoid data accurate)

end Correctness

/-- Lemma 6.3 gives a deterministic polynomial-time predicate whose accepting
witnesses count precisely the positive preimages at a separated dyadic target. -/
theorem shiftedTargetExactCount_spec :
    ∃ verifier : Language, verifier ∈ P ∧
      ∀ (z : List Bool) (hz : ValidPermutationTriple z) (hb : inputIsBalanced z),
        let n := inputDimension z
        let u := inputPermutation 0 z hz
        let v := inputPermutation 1 z hz
        let w := inputPermutation 2 z hz
        let bal := (inputIsBalanced_iff z hz).mp hb
        2 ≤ n → ∀ (p : TargetDyadicPair (coordinateDimension n)), p.center ∈ targetBox n →
          0 < p.radius → p.radius ≤ 1 → ¬ NearPolarExceptional u v w bal p.radius p.center →
          Nonempty ({bits : List Bool // pair (pair z p.code) bits ∈ verifier} ≃
            evImDistanceFiber u v w p.center) :=
  ⟨{code | shiftedTargetVerifier code}, mem_P_of_fpPred shiftedTargetVerifier_fpPred,
    fun z hz hb hn p ht hτ hτ₁ havoid =>
      ⟨shiftedTargetWitnessEquiv z hz hb p hn ht hτ hτ₁ havoid⟩⟩

end Sandwich
