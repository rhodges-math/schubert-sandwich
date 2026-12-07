import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelAsm.Sched

/-! # Tests selection, assembly: reading the stages -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- At a valid index the initial source register contains the corresponding input bit. -/
theorem selBitSource_read {width : ℕ} (input : Fin width → Bool) {i : ℕ} (hi : i < width) :
    (bitSource width).contents input 0 i = input ⟨i, hi⟩ :=
  bitSource_contents input ⟨i, hi⟩

/-! ## The option arm -/

section Arm

variable (P : LayerSchedule) (f : Fin (P.literalCount + 2) → Bool)

private theorem optArm_inner_core {k : ℕ} (hk : k < P.width) :
    ((bitSource (P.literalCount + 2)).extendWith P AddressedGate.copy).contents f
        ((bitSource (P.literalCount + 2)).extendWith P AddressedGate.copy).depth k =
      P.contents (fun i => f ⟨i.val, by omega⟩) P.depth k := by
  rw [LayerSchedule.extendWith_core _ _ _ _ hk]
  congr 1
  funext i
  exact selBitSource_read f (by omega)

private theorem optArm_inner_kept {k : ℕ} (hk : k < P.literalCount + 2) :
    ((bitSource (P.literalCount + 2)).extendWith P AddressedGate.copy).contents f
        ((bitSource (P.literalCount + 2)).extendWith P AddressedGate.copy).depth (P.width + k) =
      f ⟨k, hk⟩ := by
  rw [LayerSchedule.extendWith_kept _ _ _ _ hk]
  exact selBitSource_read f hk

private theorem exists_fin_four (G : ℕ → Bool) :
    decide (∃ j : Fin (2 ^ 2), G j.val = true) = (G 0 || G 1 || G 2 || G 3) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨⟨j, hj⟩, h⟩
    interval_cases j <;> simp [h]
  · intro h
    simp only [Bool.or_eq_true] at h
    rcases h with ((h | h) | h) | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩

/-- Wire `0`: the negated flag. -/
theorem optArm_flag (hP : 0 < P.width) :
    (optArm P).contents f (optArm P).depth 0 =
      !(P.contents (fun i => f ⟨i.val, by omega⟩) P.depth 0 &&
        f ⟨P.literalCount, by omega⟩ && f ⟨P.literalCount + 1, by omega⟩) := by
  rw [LayerSchedule.extendWith_core _ _ _ _ (show 0 < (balancedDisjunction 2).width by decide)]
  refine Eq.trans ((LayerSchedule.eval_eq_contents (balancedDisjunction 2) _ (0 : Fin 1)).symm) ?_
  rw [balancedDisjunction_eval]
  have r0 : (optFlagRoute P.width P.literalCount 0).eval
      (((bitSource (P.literalCount + 2)).extendWith P AddressedGate.copy).contents f
        ((bitSource (P.literalCount + 2)).extendWith P AddressedGate.copy).depth) =
      !(P.contents (fun i => f ⟨i.val, by omega⟩) P.depth 0) := by
    simp only [optFlagRoute, ite_true, AddressedGate.eval]
    rw [optArm_inner_core P f hP]
  have r1 : (optFlagRoute P.width P.literalCount 1).eval
      (((bitSource (P.literalCount + 2)).extendWith P AddressedGate.copy).contents f
        ((bitSource (P.literalCount + 2)).extendWith P AddressedGate.copy).depth) =
      !(f ⟨P.literalCount, by omega⟩) := by
    simp only [optFlagRoute, one_ne_zero, ite_false, ite_true, AddressedGate.eval]
    have := optArm_inner_kept P f (k := P.literalCount) (by omega)
    rw [this]
  have r2 : (optFlagRoute P.width P.literalCount 2).eval
      (((bitSource (P.literalCount + 2)).extendWith P AddressedGate.copy).contents f
        ((bitSource (P.literalCount + 2)).extendWith P AddressedGate.copy).depth) =
      !(f ⟨P.literalCount + 1, by omega⟩) := by
    simp only [optFlagRoute, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ite_false, ite_true,
      AddressedGate.eval]
    have := optArm_inner_kept P f (k := P.literalCount + 1) (by omega)
    rw [← Nat.add_assoc] at this
    rw [this]
  have r3 : (optFlagRoute P.width P.literalCount 3).eval
      (((bitSource (P.literalCount + 2)).extendWith P AddressedGate.copy).contents f
        ((bitSource (P.literalCount + 2)).extendWith P AddressedGate.copy).depth) = false := by
    simp [optFlagRoute, AddressedGate.eval]
  rw [exists_fin_four (fun i => (optFlagRoute P.width P.literalCount i).eval
    (((bitSource (P.literalCount + 2)).extendWith P AddressedGate.copy).contents f
      ((bitSource (P.literalCount + 2)).extendWith P AddressedGate.copy).depth)), r0, r1, r2, r3]
  cases P.contents (fun i => f ⟨i.val, by omega⟩) P.depth 0 <;>
    cases f ⟨P.literalCount, by omega⟩ <;> cases f ⟨P.literalCount + 1, by omega⟩ <;> decide

/-- Wires `4 + j`: the pass block. -/
theorem optArm_out {j : ℕ} (hj : j < P.width) :
    (optArm P).contents f (optArm P).depth (4 + j) =
      P.contents (fun i => f ⟨i.val, by omega⟩) P.depth j := by
  have h := LayerSchedule.extendWith_kept
    ((bitSource (P.literalCount + 2)).extendWith P AddressedGate.copy) (balancedDisjunction 2)
    (optFlagRoute P.width P.literalCount) f
    (k := j) (by rw [LayerSchedule.extendWith_width]; exact lt_max_of_lt_right (by omega))
  exact h.trans (optArm_inner_core P f hj)

end Arm

/-! ## Stages one and two -/

section Stages

variable (cand pass : ℕ → ℕ → ℕ → ℕ → LayerSchedule) (q d r c : ℕ)
  (X : Fin (scaledPolynomialRecordWidth q) → Bool)

/-- The candidate bank of the first stage has the same bits as the candidate circuit run alone. -/
theorem selStage1_cand (hL : (cand q d r c).literalCount = scaledPolynomialRecordWidth q)
    {k : ℕ} (hk : k < (cand q d r c).width) :
    (selStage1 cand q d r c).contents X (selStage1 cand q d r c).depth k =
      (cand q d r c).contents (fun i => X (Fin.cast hL i)) (cand q d r c).depth k := by
  rw [LayerSchedule.extendWith_core _ _ _ _ hk]
  congr 1
  funext i
  exact selBitSource_read X (hL ▸ i.isLt)

/-- The first stage carries the polynomial input through unchanged after the candidate bank. -/
theorem selStage1_record {i : ℕ} (hi : i < scaledPolynomialRecordWidth q) :
    (selStage1 cand q d r c).contents X (selStage1 cand q d r c).depth
        ((cand q d r c).width + i) = X ⟨i, hi⟩ := by
  rw [LayerSchedule.extendWith_kept _ _ _ _ hi]
  exact selBitSource_read X hi

/-- Each option word in the second stage runs its pass circuit with the routed polynomial and split
data. -/
theorem selStage2_arm (o : Fin (2 ^ selOptBits q)) {j : ℕ}
    (hj : j < (optArm (pass q d r c)).width) :
    (selStage2 cand pass q d r c).contents X (selStage2 cand pass q d r c).depth
        (o.val * (optArm (pass q d r c)).width + j) =
      (optArm (pass q d r c)).contents
        (fun i => (optGate q d (cand q d r c).width o.val i.val).eval
          ((selStage1 cand q d r c).contents X (selStage1 cand q d r c).depth))
        (optArm (pass q d r c)).depth j := by
  have hk : o.val * (optArm (pass q d r c)).width + j <
      ((optArm (pass q d r c)).replicate (2 ^ selOptBits q)).width := by
    change _ < 2 ^ selOptBits q * _
    have := o.isLt
    nlinarith
  rw [LayerSchedule.extendWith_core _ _ _ _ hk]
  exact replicate_blockRoute (optArm (pass q d r c)) _ _ o ⟨j, hj⟩

end Stages

end RelativizedClasses
