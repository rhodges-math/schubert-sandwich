import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RegisterBanks
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Product.Arms

/-! # Select equal-width candidate records through a Boolean mask -/

namespace RelativizedClasses

open Complexity

/-- The input bank stores the mask followed by one candidate array per output bit. -/
def maskedBankInputs {q bits : ℕ} (mask : Fin (2 ^ q) → Bool)
    (records : Fin (2 ^ q) → Fin bits → Bool) : Fin (2 ^ q + bits * 2 ^ q) → Bool :=
  (bitSource (2 ^ q)).carryInputs mask
    ((bitSource (2 ^ q)).packBlocks fun b j => records j b)

/-- Filter each addressed candidate bit by the selected record mask. -/
def maskedBankRoute (q wire : ℕ) : AddressedGate :=
  .conj (wire % 2 ^ q) (2 ^ q + wire)

/-- For each bit, reduce the masked candidate array by parallel disjunction. -/
abbrev maskedBankStage (q bits : ℕ) : LayerSchedule :=
  (bitSource (2 ^ q + bits * 2 ^ q)).routeInto ((balancedDisjunction q).replicate bits)
    (maskedBankRoute q)

/-- The low bit in each reduction block is that output bit. -/
abbrev maskedBankSchedule (q bits : ℕ) : LayerSchedule :=
  (maskedBankStage q bits).routeInto (bitSource bits) (fun wire => .copy (wire * 2 ^ q))

private theorem maskedBankRoute_pack {q bits : ℕ} (mask : Fin (2 ^ q) → Bool)
    (records : Fin (2 ^ q) → Fin bits → Bool) :
    let C := balancedDisjunction q
    let n := 2 ^ q
    let input := maskedBankInputs mask records
    (fun i : Fin (C.replicate bits).literalCount => (maskedBankRoute q i.val).eval
      ((bitSource (n + bits * n)).contents input 0)) =
        C.packBlocks fun b j => mask j && records j b := by
  intro C n input
  funext i
  obtain ⟨b, j, he⟩ := exists_block_address (show Fin (bits * n) from i)
  have hd : i.val / n = b.val := he ▸ block_address_div b j
  have hm : i.val % n = j.val := he ▸ block_address_mod b j
  rw [maskedBankRoute, AddressedGate.eval]
  have hrhs : C.packBlocks (fun b j => mask j && records j b) i = (mask j && records j b) := by
    change (if h : i.val % n < n then mask ⟨i.val % n, h⟩ && records ⟨i.val % n, h⟩
      ⟨i.val / n, by exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos q)).mpr i.isLt⟩ else false) = _
    simp only [hm, hd, dite_eq_left j.isLt]
    rfl
  rw [hrhs]
  change ((bitSource (n + bits * n)).contents input 0 (i.val % n) &&
    (bitSource (n + bits * n)).contents input 0 (n + i.val)) = _
  rw [hm]
  let a : Fin (n + bits * n) := ⟨j.val, j.isLt.trans_le (Nat.le_add_right _ _)⟩
  let t : Fin (bits * n) := ⟨i.val, i.isLt⟩
  let k : Fin (n + bits * n) := ⟨n + t.val, Nat.add_lt_add_left t.isLt n⟩
  change ((bitSource (n + bits * n)).contents input 0 a.val &&
    (bitSource (n + bits * n)).contents input 0 k.val) = _
  rw [bitSource_contents input a, bitSource_contents input k]
  have hfirst : input a = mask j := by
    change (if h : j.val < n then (bitSource n).contents mask 0 j.val else _) = _
    rw [dite_eq_left j.isLt]
    exact bitSource_contents mask j
  have hsecond : input k = records j b := by
    have h : ¬ n + t.val < n := by omega
    change (if h : n + t.val < n then _ else (bitSource n).packBlocks
      (fun b j => records j b) ⟨n + t.val - n, _⟩) = _
    rw [dite_eq_right h]
    have hk : (⟨n + t.val - n, by omega⟩ : Fin (bits * n)) = t :=
      Fin.ext (Nat.add_sub_cancel_left _ _)
    conv_lhs => rw [hk]
    change (if h : i.val % n < n then records ⟨i.val % n, h⟩ ⟨i.val / n, _⟩ else false) = _
    rw [hm, dite_eq_left j.isLt]
    congr 1
    exact Fin.ext hd
  rw [hfirst, hsecond]

/-- The reduction returns whether any selected candidate supplies this bit. -/
theorem maskedBankSchedule_eval {q bits : ℕ} (mask : Fin (2 ^ q) → Bool)
    (records : Fin (2 ^ q) → Fin bits → Bool) (b : Fin bits) :
    (maskedBankSchedule q bits).circuit.eval (maskedBankInputs mask records) b =
      decide (∃ j, mask j = true ∧ records j b = true) := by
  let C := balancedDisjunction q
  let input := maskedBankInputs mask records
  let vals := fun (b : Fin bits) (j : Fin (2 ^ q)) => mask j && records j b
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents]
  change (maskedBankStage q bits).contents input (maskedBankStage q bits).depth (b.val * 2 ^ q) = _
  rw [LayerSchedule.routeInto_contents, maskedBankRoute_pack]
  let j : Fin C.width := 0
  change (C.replicate bits).contents (C.packBlocks vals) C.depth (b.val * C.width + j.val) = _
  rw [C.replicate_contents vals C.depth b j]
  change C.contents (vals b) C.depth ((0 : Fin 1).val) = _
  rw [← C.eval_eq_contents (vals b) (0 : Fin 1), balancedDisjunction_eval]
  simp only [vals, Bool.and_eq_true]

/-- A one-hot mask reads exactly the corresponding record. -/
theorem maskedBankSchedule_single {q bits : ℕ} (mask : Fin (2 ^ q) → Bool)
    (records : Fin (2 ^ q) → Fin bits → Bool) (chosen : Fin (2 ^ q))
    (h : ∀ j, mask j = true ↔ j = chosen) (b : Fin bits) :
    (maskedBankSchedule q bits).circuit.eval (maskedBankInputs mask records) b = records
      chosen b := by
  rw [maskedBankSchedule_eval]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, h, exists_eq_left]

/-- The mask and selection circuit uses only fixed-radix addresses. -/
theorem maskedBankDirectory {q bits : List Bool → ℕ} (hq : UnaryFn q) (hb : DirectoryNat bits) :
    LayerDirectory (fun x => maskedBankSchedule (q x) (bits x)) := by
  let n := DirectoryNat.twoPow hq
  let C := (balancedDisjunctionDirectory hq).replicate hb
  have H : LayerDirectory (fun x => maskedBankStage (q x) (bits x)) := by
    apply (LayerDirectory.source (n.add (hb.mul n))).routeInto C
    intro shape layer wire hs _ hw
    let w := n.comp hs
    exact .conj (hw.mod w) (w.add hw)
  apply H.routeInto (LayerDirectory.source hb)
  intro shape layer wire hs _ hw
  exact .copy (hw.mul (n.comp hs))

end RelativizedClasses
