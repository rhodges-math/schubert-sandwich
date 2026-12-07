import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.Construction.SignSummaryCircuit
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Layout.PackedTwoRecords

/-! # Read the endpoint and crossing fields of concatenated sign summaries -/

namespace RelativizedClasses

open PolynomialSystems

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- A count bit occupies the low count prefix. -/
theorem signSummaryBits_count {q : ℕ} (r : SignSummary (Word q)) (i : Fin (2 ^ q)) :
    signSummaryBits r (i.castLE (Nat.le_add_right _ _)) = modularBit r.count i := by
  unfold signSummaryBits
  simp only [Fin.val_castLE, dite_eq_left i.isLt]

/-- The three sign fields occupy fixed offsets after the count. -/
theorem signSummaryBits_field {q : ℕ} (r : SignSummary (Word q)) (i : Fin 3) :
    signSummaryBits r ⟨2 ^ q + i.val, Nat.add_lt_add_left i.isLt _⟩ = signSummaryField r i := by
  unfold signSummaryBits
  rw [dite_eq_right (show ¬ 2 ^ q + i.val < 2 ^ q by omega)]
  exact congrArg (signSummaryField r) (Fin.ext (Nat.add_sub_cancel_left _ _))

private theorem signSummaryFlags_packed {q : ℕ} (a b : SignSummary (Word q)) :
    let args := carryInputs (signSummaryBits a) (signSummaryBits b)
    (fun i : Fin 6 => (signSummaryLoadFlags q i.val).eval ((bitSource _).contents args 0)) =
      carryInputs (signSummaryField a) (signSummaryField b) := by
  intro args
  funext i
  let n := 2 ^ q
  let j : Fin 3 := ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩
  let k : Fin (n + 3) := ⟨n + j.val, Nat.add_lt_add_left j.isLt _⟩
  by_cases hi : i.val < 3
  · have h : i.val / 3 = 0 := Nat.div_eq_of_lt hi
    have he : i.val % 3 = i.val := Nat.mod_eq_of_lt hi
    simp only [signSummaryLoadFlags, h, zero_mul, zero_add, AddressedGate.eval, carryInputs,
      dite_eq_left hi]
    change (bitSource _).contents args 0 k.val = signSummaryField a ⟨i.val, hi⟩
    exact (bitSource_carryInputs_first (signSummaryBits a) (signSummaryBits b) k).trans
      ((signSummaryBits_field a j).trans (by simp only [j, he]))
  · have h : i.val / 3 = 1 := by have h := i.isLt; omega
    have he : i.val % 3 = i.val - 3 := by have h := i.isLt; omega
    simp only [signSummaryLoadFlags, h, one_mul, AddressedGate.eval, carryInputs, dite_eq_right hi]
    change (bitSource _).contents args 0 (n + 3 + k.val) = _
    exact (bitSource_carryInputs_second (signSummaryBits a) (signSummaryBits b) k).trans
      ((signSummaryBits_field b j).trans (by simp only [j, he]))

private theorem signSummaryCounts_packed {q : ℕ} (a b : SignSummary (Word q)) :
    let args := carryInputs (signSummaryBits a) (signSummaryBits b)
    (fun i : Fin (2 * 2 ^ q) => (signSummaryLoadCounts q i.val).eval ((bitSource _).contents
      args 0)) =
      carryInputs (modularBit a.count) (modularBit b.count) := by
  intro args
  funext i
  let n := 2 ^ q
  by_cases hi : i.val < 2 ^ q
  · simp only [signSummaryLoadCounts, ite_eq_left hi, AddressedGate.eval, carryInputs,
    dite_eq_left hi]
    let j : Fin n := ⟨i.val, hi⟩
    exact (bitSource_carryInputs_first (signSummaryBits a) (signSummaryBits b)
      (j.castLE (Nat.le_add_right _ _))).trans (signSummaryBits_count a j)
  · have h : i.val < 2 * n := i.isLt
    let j : Fin n := ⟨i.val - n, by omega⟩
    have haddr : i.val + 3 = n + 3 + j.val := by change _ = _ + (i.val - n); omega
    simp only [signSummaryLoadCounts, ite_eq_right hi, AddressedGate.eval, carryInputs,
      dite_eq_right hi, haddr]
    exact (bitSource_carryInputs_second (signSummaryBits a) (signSummaryBits b)
      (j.castLE (Nat.le_add_right _ _))).trans (signSummaryBits_count b j)

/-- The flag frame carries both counts unchanged and returns the tested flags. -/
theorem signSummaryFlagFrame_run {q : ℕ} (a b : SignSummary (Word q)) :
    let F := signSummaryFlagFrame q
    let C := signSummaryFlagSchedule
    let args := carryInputs (signSummaryBits a) (signSummaryBits b)
    let flags := carryInputs (signSummaryField a) (signSummaryField b)
    (∀ i : Fin 4, F.contents args F.depth i.val = C.circuit.eval flags i) ∧
      ∀ j : Fin (2 * 2 ^ q), F.contents args F.depth (C.width + j.val) =
        carryInputs (modularBit a.count) (modularBit b.count) j := by
  intro F C args flags
  have h := LayerSchedule.routeCarryAlong_contents (bitSource (2 * (2 ^ q + 3))) C (2 * 2 ^ q)
    (signSummaryLoadFlags q) (signSummaryLoadCounts q) args
  change F.contents args F.depth = _ at h
  rw [h, signSummaryFlags_packed, signSummaryCounts_packed]
  constructor
  · intro i
    rw [C.carryAlong_core _ _ (i.isLt.trans_le C.resultCount_le)]
    exact (C.eval_eq_contents flags i).symm
  · intro j
    exact C.carryAlong_retained _ _ le_rfl j

end RelativizedClasses
