import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Integer.GridCoeffDir
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Geometric.NumeratorFrames

/-! # A bank of all Vandermonde powers at consecutive integer samples -/

namespace RelativizedClasses

open Complexity

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Load the row number as the base of its entire power bank. -/
def integerGridPowerGate (q wire : ℕ) : AddressedGate :=
  let width := (powerBank q).width
  .constant ((wire / width).testBit (wire % width))

/-- Compute the Vandermonde entries, retaining the given sample words. -/
abbrev integerGridPowerFrame (q : ℕ) : LayerSchedule :=
  let B := (powerBank q).replicate (2 ^ q)
  (bitSource (2 ^ q * 2 ^ q)).routeInto (B.carryAlong (2 ^ q * 2 ^ q))
    (B.carryRoute (integerGridPowerGate q) AddressedGate.copy)

/-- The sample input is contiguous, with one power-of-two block per row. -/
def integerGridSampleBits {q : ℕ} (samples : Fin (2 ^ q) → ℤ) (i : Fin (2 ^ q * 2 ^ q)) : Bool :=
  let hn := Nat.two_pow_pos q
  modularBit (samples ⟨i.val / 2 ^ q, (Nat.div_lt_iff_lt_mul hn).mpr i.isLt⟩ : Word q)
    ⟨i.val % 2 ^ q, Nat.mod_lt _ hn⟩

/-- Read one given sample by row and bit. -/
theorem integerGridSampleBits_at {q : ℕ} (samples : Fin (2 ^ q) → ℤ) (i b : Fin (2 ^ q)) :
    integerGridSampleBits samples ⟨i.val * 2 ^ q + b.val, block_address_lt i b⟩ =
      modularBit (samples i : Word q) b := by
  simp only [integerGridSampleBits, block_address_div i b, block_address_mod i b]

private theorem integerGridPowerInput_load (q : ℕ) (args : Fin (2 ^ q * 2 ^ q) → Bool) :
    (fun wire : Fin ((powerBank q).replicate (2 ^ q)).literalCount =>
      (integerGridPowerGate q wire.val).eval ((bitSource _).contents args 0)) =
        (powerBank q).packBlocks (fun row : Fin (2 ^ q) => modularBit (row.val : Word q)) := by
  funext wire
  obtain ⟨row, j, he⟩ := exists_block_address wire
  simp only [integerGridPowerGate, he, block_address_div row j, block_address_mod row j,
    AddressedGate.eval, LayerSchedule.packBlocks]
  by_cases hk : j.val < 2 ^ q
  · rw [dite_eq_left hk]
    exact (modularBit_natCast row.val ⟨j.val, hk⟩).symm
  · rw [dite_eq_right hk]
    have hq : q ≤ j.val := Nat.lt_two_pow_self.le.trans (le_of_not_gt hk)
    exact Nat.testBit_lt_two_pow (row.isLt.trans_le (Nat.pow_le_pow_right (by decide) hq))

/-- The frame's two sections supply powers and retained samples by row. -/
theorem integerGridPowerFrame_run {q : ℕ} (samples : Fin (2 ^ q) → ℤ) :
    let F := integerGridPowerFrame q
    let args := integerGridSampleBits samples
    let B := (powerBank q).replicate (2 ^ q)
    (∀ row col bit : Fin (2 ^ q), F.contents args F.depth
      (row.val * (powerBank q).width + (col.val * (powerSchedule q 0 q).width + bit.val)) =
        modularBit ((row.val : Word q) ^ col.val) bit) ∧
      ∀ row bit : Fin (2 ^ q), F.contents args F.depth (B.width + (row.val * 2 ^ q + bit.val)) =
        modularBit (samples row : Word q) bit := by
  intro F args B
  let S := powerBank q
  let n := 2 ^ q
  have hrun := LayerSchedule.routeCarryAlong_contents (bitSource (n * n)) B (n * n)
    (integerGridPowerGate q) AddressedGate.copy args
  change F.contents args F.depth = _ at hrun
  have hretain : (fun i : Fin (n * n) => (AddressedGate.copy i.val).eval
      ((bitSource (n * n)).contents args 0)) = args := by
    funext i
    exact bitSource_contents args i
  rw [hrun, integerGridPowerInput_load, hretain]
  constructor
  · intro row col bit
    let addr := col.val * (powerSchedule q 0 q).width + bit.val
    have ha : addr < S.width := by
      let k : Fin (powerSchedule q 0 q).width := bit.castLE ((powerSchedule q 0 q).resultCount_le)
      exact (block_address_lt col k).trans_le (le_max_right _ _)
    let j : Fin S.width := ⟨addr, ha⟩
    have hwire : row.val * S.width + j.val < B.width := block_address_lt row j
    rw [B.carryAlong_core _ _ hwire, S.replicate_contents _ _ row j]
    exact powerBank_contents (row.val : Word q) col bit
  · intro row bit
    let k : Fin (n * n) := ⟨row.val * n + bit.val, block_address_lt row bit⟩
    change (B.carryAlong (n * n)).contents
      (B.carryInputs (S.packBlocks (fun row : Fin n => modularBit (row.val : Word q))) args)
        B.depth (B.width + k.val) = _
    rw [B.carryAlong_retained _ _ le_rfl k]
    exact integerGridSampleBits_at samples row bit

/-- Static addresses and bit tests define each power-bank input. -/
theorem integerGridPowerDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => integerGridPowerFrame (q x)) := by
  let n := DirectoryNat.twoPow hq
  let B := powerBankDirectory hq
  apply (LayerDirectory.source (n.mul n)).routeCarryAlong (B.replicate n) (n.mul n)
  · intro shape layer wire hs _ hw
    let w := B.width.comp hs
    exact DirectoryGate.test ((hw.div w).testBit (hw.mod w))
  · intro shape layer wire hs _ hw
    exact .copy hw

end RelativizedClasses
