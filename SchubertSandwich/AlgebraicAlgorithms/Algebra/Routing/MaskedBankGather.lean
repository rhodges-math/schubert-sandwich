import SchubertSandwich.AlgebraicAlgorithms.Algebra.Readout.MaskedBankReadout

/-! # Loading one-hot record selection from an existing frame -/

namespace RelativizedClasses

open Complexity

/-- The first prefix reads mask bits; later words gather the lane for each requested bit. -/
def maskedBankGatherRoute (q : ℕ) (maskAddr : ℕ → ℕ) (recordAddr : ℕ → ℕ → ℕ)
    (wire : ℕ) : AddressedGate :=
  if wire < 2 ^ q then .copy (maskAddr wire)
  else
    let k := wire - 2 ^ q
    .copy (recordAddr (k % 2 ^ q) (k / 2 ^ q))

private theorem maskedBankGatherRoute_inputs {q bits : ℕ}
    (maskAddr : ℕ → ℕ) (recordAddr : ℕ → ℕ → ℕ) (read : ℕ → Bool) :
    let mask := fun i : Fin (2 ^ q) => read (maskAddr i.val)
    let records := fun (i : Fin (2 ^ q)) (b : Fin bits) => read (recordAddr i.val b.val)
    (fun i : Fin (2 ^ q + bits * 2 ^ q) => (maskedBankGatherRoute q maskAddr recordAddr
      i.val).eval read) =
      maskedBankInputs mask records := by
  intro mask records
  funext i
  by_cases h : i.val < 2 ^ q
  · simp only [maskedBankGatherRoute, maskedBankInputs, ite_eq_left h, AddressedGate.eval,
      LayerSchedule.carryInputs, dite_eq_left h]
    exact (bitSource_contents mask ⟨i.val, h⟩).symm
  · let k : Fin (bits * 2 ^ q) := ⟨i.val - 2 ^ q, by have hi := i.isLt; omega⟩
    obtain ⟨b, j, hk⟩ := exists_block_address k
    have hm : k.val % 2 ^ q = j.val := hk ▸ block_address_mod b j
    have hd : k.val / 2 ^ q = b.val := hk ▸ block_address_div b j
    simp only [maskedBankGatherRoute, ite_eq_right h, AddressedGate.eval, maskedBankInputs,
      LayerSchedule.carryInputs, dite_eq_right h]
    change read (recordAddr (k.val % 2 ^ q) (k.val / 2 ^ q)) =
      (bitSource (2 ^ q)).packBlocks (fun b j => records j b) k
    simp only [LayerSchedule.packBlocks, hm, hd, dite_eq_left j.isLt, records]

/-- A one-hot mask yields the indicated source bit at every output address. -/
theorem maskedBankGather_single {source : LayerSchedule} {q bits : ℕ}
    (input : Fin source.literalCount → Bool) (maskAddr : ℕ → ℕ) (recordAddr : ℕ → ℕ → ℕ)
    (chosen : Fin (2 ^ q))
    (h : ∀ j : Fin (2 ^ q), source.contents input source.depth (maskAddr j.val) = true ↔ j = chosen)
    (b : Fin bits) :
    let S := source.routeInto (maskedBankSchedule q bits) (maskedBankGatherRoute q maskAddr
      recordAddr)
    S.contents input S.depth b.val = source.contents input source.depth (recordAddr chosen.val
      b.val) := by
  intro S
  rw [LayerSchedule.routeInto_contents, maskedBankGatherRoute_inputs]
  exact ((maskedBankSchedule q bits).eval_eq_contents _ b).symm.trans
    (maskedBankSchedule_single _ _ chosen h b)

/-- The one-hot selector only asks the source for the relevant mask and record positions. -/
theorem maskedBankGatherDirectory {source : List Bool → LayerSchedule} (hs : LayerDirectory source)
    {q bits : List Bool → ℕ} (hq : UnaryFn q) (hb : DirectoryNat bits)
    {maskAddr : List Bool → ℕ → ℕ} {recordAddr : List Bool → ℕ → ℕ → ℕ}
    (hm : ∀ {shape : List Bool → List Bool} {slot : List Bool → ℕ},
      shape ∈ FP → DirectoryNat slot → DirectoryNat (fun x => maskAddr (shape x) (slot x)))
    (hr : ∀ {shape : List Bool → List Bool} {slot bit : List Bool → ℕ},
      shape ∈ FP → DirectoryNat slot → DirectoryNat bit →
        DirectoryNat (fun x => recordAddr (shape x) (slot x) (bit x))) :
    LayerDirectory (fun x => (source x).routeInto (maskedBankSchedule (q x) (bits x))
      (maskedBankGatherRoute (q x) (maskAddr x) (recordAddr x))) := by
  apply hs.routeInto (maskedBankDirectory hq hb)
  intro shape layer wire hp _ hw
  let n := (DirectoryNat.twoPow hq).comp hp
  let k := hw.sub n
  exact .branch (hw.lt n) (.copy (hm hp hw)) (.copy (hr hp (k.mod n) (k.div n)))

end RelativizedClasses
