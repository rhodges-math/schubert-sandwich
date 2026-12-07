import SchubertSandwich.Paper.DyadicPointwise
import SchubertSandwich.Paper.RationalTargetWitness
import SchubertSandwich.Paper.RationalTargetEncoding
import SchubertSandwich.Paper.SourceCenterAccuracy

/-! # Pointwise witness counts and rational-target membership -/

namespace Sandwich

open Complexity Encodings CompactIncidence SchubertIntersections

attribute [local irreducible] inputDimension cubeCenterCoefficientData rationalWitnessData
  rationalTargetPoint

private theorem lowerWitness_iff {n p : ℕ} (coeffs : CubeIndex n p →
    CubeCovers.RationalAffineData (coordinateDimension n)) (index : CubeIndex n p)
    (j : ℕ) (t : Fin (coordinateDimension n) → ℝ) (hn : 0 < coefficientCap n) :
    (coeffs index).marker ≤ 1 ∧ j = 0 ∧ dyadicCubeGood p (coeffs index) ∧
      t ∈ dyadicCubeInner p (coeffs index) ↔
      ∃ hj : j < coefficientCap n, (index, ⟨j, hj⟩) ∈ dyadicLowerWitnesses coeffs t := by
  constructor
  · rintro ⟨hretained, rfl, hgood, hinner⟩
    refine ⟨hn, (mem_dyadicLowerWitnesses coeffs t (index, ⟨0, hn⟩)).mpr ?_⟩
    exact ⟨⟨hretained, dyadicCubeInner_subset_outer_of_good (coeffs index) hgood hinner,
      Or.inr rfl⟩, hgood, hinner⟩
  · rintro ⟨hj, hm⟩
    obtain ⟨⟨hretained, _, hslot⟩, hgood, hinner⟩ :=
      (mem_dyadicLowerWitnesses coeffs t (index, ⟨j, hj⟩)).mp hm
    exact ⟨hretained, hslot.resolve_left (fun hbad => hbad hgood), hgood, hinner⟩

private theorem upperWitness_iff {n p : ℕ} (coeffs : CubeIndex n p →
    CubeCovers.RationalAffineData (coordinateDimension n)) (index : CubeIndex n p)
    (j : ℕ) (t : Fin (coordinateDimension n) → ℝ) :
    (coeffs index).marker ≤ 1 ∧ (j = 0 ∨ ¬ dyadicCubeGood p (coeffs index)) ∧
      j < coefficientCap n ∧ t ∈ dyadicCubeOuter p (coeffs index) ↔
      ∃ hj : j < coefficientCap n, (index, ⟨j, hj⟩) ∈ dyadicUpperWitnesses coeffs t := by
  constructor
  · rintro ⟨hretained, hslot, hj, houter⟩
    exact ⟨hj, (mem_dyadicUpperWitnesses coeffs t (index, ⟨j, hj⟩)).mpr
      ⟨hretained, houter, hslot.elim Or.inr Or.inl⟩⟩
  · rintro ⟨hj, hm⟩
    obtain ⟨hretained, houter, hslot⟩ :=
      (mem_dyadicUpperWitnesses coeffs t (index, ⟨j, hj⟩)).mp hm
    exact ⟨hretained, hslot.elim Or.inr Or.inl, hj, houter⟩

private theorem rationalWitness_membership (code : List Bool) (h : RationalWitnessWellFormed code) :
    let x := rationalWitnessData code
    let coeffs := cubeCenterCoefficientData x.instanceCode x.exponent
    let j := rationalWitnessSlot code
    (RationalLowerWitness code ↔ ∃ hj : j < coefficientCap x.rank,
      (x.index, ⟨j, hj⟩) ∈ dyadicLowerWitnesses coeffs x.target) ∧
    (RationalUpperWitness code ↔ ∃ hj : j < coefficientCap x.rank,
      (x.index, ⟨j, hj⟩) ∈ dyadicUpperWitnesses coeffs x.target) := by
  dsimp only
  let x : RationalTargetRecord := rationalWitnessData code
  let coeffs := cubeCenterCoefficientData x.instanceCode x.exponent
  let j := rationalWitnessSlot code
  have hr : 2 ≤ x.rank := h.1
  have hd : 0 < coordinateDimension x.rank := by unfold coordinateDimension; positivity
  have hcap : 0 < coefficientCap x.rank := Nat.pow_pos hd
  have lower := rationalLowerWitness_iff code h
  have upper := rationalUpperWitness_iff code h
  dsimp only at lower upper
  rw [rationalWitnessData_data code] at lower upper
  exact ⟨lower.trans (lowerWitness_iff coeffs x.index j x.target hcap),
    upper.trans (upperWitness_iff coeffs x.index j x.target)⟩

/-- At every admissible mesh the two witness counts bound the coefficient. The exact
rational-target algorithms decide membership in those same witness sets. -/
theorem pointwise_spec :
    (∀ (z : List Bool) (hz : ValidPermutationTriple z) (_hb : inputIsBalanced z),
      let n := inputDimension z
      2 ≤ n → ∀ p, DyadicMeshAdmissible n p → ∀ t ∈ targetBox n,
        let c := schubertCoefficient (inputPermutation 0 z hz) (inputPermutation 1 z hz)
          (inputPermutation 2 z hz)
        let coeffs := cubeCenterCoefficientData z p
        (dyadicLowerWitnesses coeffs t).card ≤ c ∧ c ≤ (dyadicUpperWitnesses coeffs t).card) ∧
    FPPred RationalLowerWitness ∧ FPPred RationalUpperWitness ∧
    (∀ (code : List Bool), RationalWitnessWellFormed code →
      let x := rationalWitnessData code
      let coeffs := cubeCenterCoefficientData x.instanceCode x.exponent
      let j := rationalWitnessSlot code
      (RationalLowerWitness code ↔ ∃ hj : j < coefficientCap x.rank,
        (x.index, ⟨j, hj⟩) ∈ dyadicLowerWitnesses coeffs x.target) ∧
      (RationalUpperWitness code ↔ ∃ hj : j < coefficientCap x.rank,
        (x.index, ⟨j, hj⟩) ∈ dyadicUpperWitnesses coeffs x.target)) ∧
    ∀ {d b : ℕ} (t : Fin d → ℚ)
      (hb : ∀ i, (t i).num.natAbs < 2 ^ b ∧ (t i).den ≤ 2 ^ b),
      (rationalTargetCode t hb).length = 2 * b + 2 + 3 * d * b ∧
      ∀ i, rationalTargetPoint (rationalTargetCommonNum (rationalTargetCode t hb) d)
        (rationalTargetCommonDen (rationalTargetCode t hb) d) i = t i := by
  refine ⟨?_, rationalWitness_fpPred.1, rationalWitness_fpPred.2, rationalWitness_membership,
    fun t hb => ⟨rationalTargetCode_length t hb, rationalTargetCode_fraction t hb⟩⟩
  intro z hz hb
  dsimp only
  intro hn p hp t ht
  exact dyadicPointwise _ hn _ _ _ ((inputIsBalanced_iff z hz).mp hb) p hp
    (cubeCenterCoefficientData z p) (fun i => by
      simpa only [dyadicCubeEvalError, Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat] using
        cubeCenterCoefficientData_accurate z hz hb p i) t ht

end Sandwich
