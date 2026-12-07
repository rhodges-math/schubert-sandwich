import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Network.Workers
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.SignUnaryDepth
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.PhysicalKeyDimensions
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Product.Reduction

/-! # Exact per-round depth and a polynomial bound on all merge layers -/

namespace RelativizedClasses

open Complexity

/-- The character-product schedule has exactly `5 * k + 5` layers. -/
theorem recoveryCharacterSchedule_depth (k : ℕ) :
    (recoveryCharacterSchedule k).depth = 5 * k + 5 := by
  change 4 + (1 + (0 + k * (4 + 1))) = _
  omega

/-- The character-entry schedule, including padding restoration, has exactly `5 * k + 11` layers. -/
theorem recoveryEntrySchedule_depth (k : ℕ) :
    (recoveryEntrySchedule k).depth = 5 * k + 11 := by
  change 0 + (1 + (recoveryCharacterSchedule k).depth) + (1 + 4) = _
  rw [recoveryCharacterSchedule_depth]
  omega

/-- Building the character matrix adds exactly `5 * k + 14` layers. -/
theorem recoveryMatrixFrame_depth (S : LayerSchedule) (q k capacity : ℕ)
    (E : RecoveryMatrixFields) :
    (recoveryMatrixFrame S q k capacity E).depth = S.depth + 5 * k + 14 := by
  change S.depth + (1 + (recoveryEntrySchedule k).depth) + (1 + 0) + (1 + 0) = _
  rw [recoveryEntrySchedule_depth]
  omega

/-- The tensor query frame has depth `10 * k + 34 + q * (2 * q + 9)` at layout exponent `q`. -/
theorem recoveryTensorQueryFrame_depth (L : SignMergePairLayout) (k : ℕ) :
    (recoveryTensorQueryFrame L k).depth = 10 * k + 34 + L.q * (2 * L.q + 9) := by
  let A := recoveryMatrixFrame L.seed L.q k L.slots (recoveryChildFields L 0)
  let E := recoveryChildFields L (matrixBitWidth L.q + L.childWidth)
  have hChild : (recoveryChildMatrices L k).depth = 10 * k + 28 := by
    change (recoveryMatrixFrame A L.q k L.slots E).depth = _
    rw [recoveryMatrixFrame_depth]
    unfold A
    rw [recoveryMatrixFrame_depth]
    change 0 + 5 * k + 14 + 5 * k + 14 = _
    omega
  have hProduct : (signTensorWordMatrix L.q L.slots L.slots).depth = 3 + L.q * (2 * L.q + 9) := by
    change 0 + (1 + (productSchedule L.q).depth) + (1 + 0) = _
    rw [productSchedule_depth]
    omega
  change (recoveryChildMatrices L k).depth + (1 + (signTensorWordMatrix L.q L.slots L.slots).depth)
    + (1 + 1) = _
  rw [hChild, hProduct]
  omega

/-- A pair merge adds `10 * k + q * (2 * q + 9) + c + 3 * t + 54` layers to the compression
depth. -/
theorem recoveryNetworkPair_depth (q slots aux t c m D wordStart k j : ℕ) :
    (recoveryNetworkPair q slots aux t c m D wordStart k j).depth =
      10 * k + q * (2 * q + 9) + c + 3 * t + 54 +
        (signTableCompression q (slots * slots) 0 0).depth := by
  let L := recoveryPairLayout q k slots aux
  let S := recoveryTensorQueryFrame L k
  let off := recoveryPairFirst k j
  let M := recoveryTensorCramer L k t c m D off wordStart
  have hMom : M.depth = S.depth + c + 3 * t + 13 := by
    unfold M recoveryTensorCramer recoveryPreparedCramer
    exact sturmPhysicalCramer_depth _ _ _ _ _ _ _ _ _
  change (signMergePairSchedule L M AddressedGate.copy).depth = _
  rw [signMergePairSchedule_depth, hMom]
  change (recoveryTensorQueryFrame L k).depth + c + 3 * t + 13 +
    (signTableCompression q (slots * slots) 0 0).depth + 7 = _
  rw [recoveryTensorQueryFrame_depth]
  change 10 * k + 34 + q * (2 * q + 9) + c + 3 * t + 13 +
    (signTableCompression q (slots * slots) 0 0).depth + 7 = _
  omega

/-- A round's depth is compression depth plus `10 * r + q * (2 * q + 9) + c + 3 * t + 56`. -/
theorem recoveryRoundWorker_depth (q slots aux t c m D wordStart levels r : ℕ) :
    (recoveryRoundWorker q slots aux t c m D wordStart levels r).depth =
      10 * r + q * (2 * q + 9) + c + 3 * t + 56 +
        (signTableCompression q (slots * slots) 0 0).depth := by
  unfold recoveryRoundWorker
  rw [signMergeRound_depth, recoveryNetworkPair_depth]
  change 0 + (10 * r + q * (2 * q + 9) + c + 3 * t + 54 +
    (signTableCompression q (slots * slots) 0 0).depth) + 2 = _
  omega

/-- The depth of variable recovery is at most the number of levels times the common upper bound for
one round. -/
theorem recoveryVariableNetwork_depth_le (q slots aux t c m D wordStart levels : ℕ) :
    (recoveryVariableNetwork q slots aux t c m D wordStart levels).depth ≤
      levels * (10 * levels + q * (2 * q + 9) + c + 3 * t + 57 +
        (signTableCompression q (slots * slots) 0 0).depth) := by
  change (∑ r ∈ Finset.range levels, ((recoveryRoundWorker q slots aux t c m D wordStart levels
    r).depth + 1)) ≤ _
  calc
    _ ≤ ∑ _ ∈ Finset.range levels,
        (10 * levels + q * (2 * q + 9) + c + 3 * t + 57 + (signTableCompression q (slots * slots)
          0 0).depth) := by
      apply Finset.sum_le_sum
      intro r hr
      rw [recoveryRoundWorker_depth]
      have h := Finset.mem_range.mp hr
      omega
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id]

end RelativizedClasses
