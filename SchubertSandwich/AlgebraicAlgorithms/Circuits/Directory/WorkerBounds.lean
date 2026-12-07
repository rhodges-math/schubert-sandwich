import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.LayerDirectory
import SchubertSandwich.RelativizedClasses.Lengths

/-! # A common polynomial budget for all compact circuit addresses -/

namespace RelativizedClasses

open Complexity

/-- A unary field with an additional binary address has one polynomial bound
throughout the entire addressed family. -/
theorem unaryWorkerField_bound {field : List Bool → ℕ → ℕ}
    (hField : UnaryFn (fun x => field (pairFst x) (Nat.fromBitsLE (pairSnd x))))
    {e : List Bool → ℕ} (hE : UnaryFn e) :
    ∃ bound : List Bool → ℕ, UnaryFn bound ∧ ∀ x i, i < 2 ^ e x → field x i ≤ bound x := by
  obtain ⟨p, hp⟩ := unaryFn_polynomial_bound hField
  let size := ((UnaryFn.const 2).mul (UnaryFn.length id_mem_FP)).add (hE.add (.const 2))
  let budget := fun x => p.eval (2 * x.length + (e x + 2))
  refine ⟨budget, polynomial_eval_unary p size, ?_⟩
  intro x i hi
  have h : i.bits.length ≤ e x := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr hi
  calc
    field x i ≤ p.eval (pair x i.bits).length := by
      simpa only [pairFst_pair, pairSnd_pair, Nat.fromBitsLE_bits] using hp (pair x i.bits)
    _ ≤ budget x := polynomial_eval_mono_nat p (by rw [pair_length]; omega)

/-- The directory's binary width gives a shared exponential workspace over
all addressed circuits, even if their exact widths differ. -/
theorem LayerDirectory.worker_workspace {worker : List Bool → ℕ → LayerSchedule}
    (hW : LayerDirectory (fun x => worker (pairFst x) (Nat.fromBitsLE (pairSnd x))))
    {e : List Bool → ℕ} (hE : UnaryFn e) :
    ∃ bound : List Bool → ℕ, UnaryFn bound ∧ ∀ x i, i < 2 ^ e x → (worker x i).width
      ≤ 2 ^ bound x := by
  obtain ⟨B, hB, hFits⟩ := unaryWorkerField_bound
    (field := fun x i => (worker x i).width.size) hW.width.size_unary hE
  exact ⟨B, hB, fun x i hi => (Nat.size_le.mp (hFits x i hi)).le⟩

end RelativizedClasses
