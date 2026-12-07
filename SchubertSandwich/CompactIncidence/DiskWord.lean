import SchubertSandwich.FlagVarieties.Charts.BigCellPoints
import SchubertSandwich.CompactIncidence.Embedding
import Mathlib.Data.List.OfFn

/-!
# Products of adjacent disk rotations

Rotation words multiply from left to right in the order of their indexed labels.
Every factor is unitary, so every word product is unitary.

## Main definitions

* `diskWord` evaluates an indexed word of adjacent rotations.

## Main results

* `diskWord_mem_unitaryGroup` states unitarity of every word product.
-/

noncomputable section

namespace CompactIncidence

open FlagVarieties

open scoped Classical

/-- Multiply the adjacent rotations in increasing order of their word positions. -/
def diskWord {n m : ℕ} (word : Fin m → Fin (n - 1)) (z : Fin m → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (List.ofFn fun i => diskRotation (word i) (z i)).prod

/-- An empty rotation word evaluates to the identity matrix. -/
theorem diskWord_nil {n : ℕ} (word : Fin 0 → Fin (n - 1)) (z : Fin 0 → ℂ) :
    diskWord word z = 1 := by
  simp only [diskWord, List.ofFn_zero, List.prod_nil]

/-- A nonempty word begins with its first factor. -/
theorem diskWord_succ {n m : ℕ} (word : Fin (m + 1) → Fin (n - 1))
    (z : Fin (m + 1) → ℂ) :
    diskWord word z = diskRotation (word 0) (z 0) *
      diskWord (fun i => word i.succ) (fun i => z i.succ) := by
  simp only [diskWord, List.ofFn_succ, List.prod_cons]

/-- A word ending in one letter appends its last rotation on the right. -/
theorem diskWord_snoc {n m : ℕ} (word : Fin (m + 1) → Fin (n - 1))
    (z : Fin (m + 1) → ℂ) :
    diskWord word z =
      diskWord (fun i => word i.castSucc) (fun i => z i.castSucc) *
        diskRotation (word (Fin.last m)) (z (Fin.last m)) := by
  simp only [diskWord, List.ofFn_succ', List.prod_concat]

/-- Every disk word is unitary. -/
theorem diskWord_mem_unitaryGroup {n m : ℕ} (word : Fin m → Fin (n - 1))
    (z : Fin m → ℂ) : diskWord word z ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  induction m with
  | zero => rw [diskWord_nil]; exact Submonoid.one_mem _
  | succ m ih =>
    rw [diskWord_succ]
    exact Submonoid.mul_mem _ (diskRotation_mem_unitaryGroup _ _) (ih _ _)

/-- Setting all disk parameters to zero gives the identity matrix. -/
theorem diskWord_zero {n m : ℕ} (word : Fin m → Fin (n - 1)) :
    diskWord word (fun _ => 0) = 1 := by
  induction m with
  | zero => exact diskWord_nil _ _
  | succ m ih =>
    rw [diskWord_succ, diskRotation_zero, one_mul]
    exact ih _

/-- The unitary disk word regarded as an invertible complex matrix. -/
def diskWordUnit {n m : ℕ} (word : Fin m → Fin (n - 1)) (z : Fin m → ℂ) :
    Matrix.GeneralLinearGroup (Fin n) ℂ :=
  Unitary.toUnits ⟨diskWord word z, diskWord_mem_unitaryGroup word z⟩

/-- Forgetting invertibility gives the sole disk-word matrix. -/
@[simp] theorem coe_diskWordUnit {n m : ℕ}
    (word : Fin m → Fin (n - 1)) (z : Fin m → ℂ) :
    (diskWordUnit word z).val = diskWord word z := rfl

/-- The empty disk word is the identity general-linear frame. -/
@[simp] theorem diskWordUnit_nil {n : ℕ}
    (word : Fin 0 → Fin (n - 1)) (z : Fin 0 → ℂ) : diskWordUnit word z = 1 := by
  apply Units.ext
  exact diskWord_nil word z

/-- The invertible disk word begins with its first unitary rotation. -/
theorem diskWordUnit_succ {n m : ℕ} (word : Fin (m + 1) → Fin (n - 1))
    (z : Fin (m + 1) → ℂ) :
    diskWordUnit word z =
      Unitary.toUnits ⟨diskRotation (word 0) (z 0), diskRotation_mem_unitaryGroup _ _⟩ *
        diskWordUnit (fun i => word i.succ) (fun i => z i.succ) := by
  apply Units.ext
  exact diskWord_succ word z
/-- The coordinate flag represented by an arbitrary disk-word matrix. -/
def diskWordFlag {n m : ℕ} (a : Fin m → Fin (n - 1)) (z : Fin m → ℂ) :
    CoordinateFlag ℂ n :=
  matrixFlag (diskWordUnit a z).val
    ((Matrix.isUnit_iff_isUnit_det _).mp (diskWordUnit a z).isUnit)

end CompactIncidence
