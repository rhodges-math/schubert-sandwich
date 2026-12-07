import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.PhasedWorker
import SchubertSandwich.Encodings.UnaryBounds

/-! # Compact indexed directories give a common polynomial bound on register address lengths -/

namespace RelativizedClasses

open Complexity Encodings

/-- A unary bound on the shape exponent covers the width and clock of every active indexed recovery
circuit. -/
theorem RecoveryIndexedSchedule.binaryBounds {workers : List Bool → ℕ → LayerSchedule}
    (hWorkers : RecoveryIndexedSchedule workers) {count : List Bool → ℕ} (hCount : UnaryFn count) :
    ∃ cap : List Bool → ℕ, UnaryFn cap ∧
      (∀ x i, i < count x → (workers x i).depth + 1 < 2 ^ cap x) ∧
      (∀ x i, i < count x → (workers x i).width < 2 ^ cap x) := by
  let W := hWorkers pairFst_mem_FP (UnaryFn.length pairSnd_mem_FP)
  let hDepth := (W.depth.add (.constant 1)).size_unary
  let hWidth := W.width.size_unary
  obtain ⟨C, k, hBound⟩ := unaryFn_sum_power_bound hDepth hWidth
  let base := fun x : List Bool => 2 * (x.length + count x) + 3
  have hBase : UnaryFn base :=
    (((UnaryFn.const 2).mul ((UnaryFn.length id_mem_FP).add hCount)).add (.const 3))
  let cap := fun x => C * (base x) ^ k
  refine ⟨cap, (UnaryFn.const C).mul (hBase.pow_const k), ?_⟩
  have hSum (x : List Bool) (i : ℕ) (hi : i < count x) :
      ((workers x i).depth + 1).size + (workers x i).width.size ≤ cap x := by
    let z := pair x (List.replicate i false)
    have h := hBound z
    simp only [z, pairFst_pair, pairSnd_pair, List.length_replicate] at h
    refine h.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left ?_ k))
    unfold base
    rw [pair_length, List.length_replicate]
    omega
  exact ⟨fun x i hi => Nat.size_le.mp ((Nat.le_add_right _ _).trans (hSum x i hi)),
    fun x i hi => Nat.size_le.mp ((Nat.le_add_left _ _).trans (hSum x i hi))⟩

end RelativizedClasses
