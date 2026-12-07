import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Construction.CompactRows
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Signed.WordCapacity
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.Directory

/-! # Resize all three fields of a padded real split record -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- A fraction fits in its signed source fields, including the positive denominator. -/
def NeffLeafFieldsFit (q : ℕ) (u : GaussianFraction) : Prop :=
  signedWordFits (2 ^ q) u.real ∧ signedWordFits (2 ^ q) u.imag ∧
    signedWordFits (2 ^ q) (u.denominator : ℤ)

/-- The split boundary's magnitude bounds imply that each field is signed-representable. -/
theorem neffLeafFieldsFit_of_bounds {q : ℕ} (u : GaussianFraction)
    (hr : u.real.natAbs < 2 ^ (2 ^ q - 1)) (hi : u.imag.natAbs < 2 ^ (2 ^ q - 1))
    (hd : u.denominator < 2 ^ (2 ^ q - 1)) : NeffLeafFieldsFit q u := by
  have fit (z : ℤ) (hz : z.natAbs < 2 ^ (2 ^ q - 1)) : signedWordFits (2 ^ q) z := by
    have hAbs : |z| < (2 : ℤ) ^ (2 ^ q - 1) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hz
    exact ⟨(abs_lt.mp hAbs).1.le, (abs_lt.mp hAbs).2⟩
  exact ⟨fit _ hr, fit _ hi, fit _ (by simpa only [Int.natAbs_natCast] using hd)⟩

private theorem NeffLeafFieldsFit.field {q : ℕ} {u : GaussianFraction}
    (h : NeffLeafFieldsFit q u) (f : Fin 3) :
    signedWordFits (2 ^ q) (gaussianFractionInputWord u (GaussianFraction.ofInt 0 0) f.val) := by
  fin_cases f
  · exact h.1
  · exact h.2.1
  · exact h.2.2

private theorem modularBit_neffResize {old new : ℕ} (ho : 0 < old) {value : ℤ}
    (hFit : signedWordFits old value) (bit : Fin new) :
    modularBit (value : ZMod (2 ^ old)) ⟨min bit.val (old - 1), by omega⟩ =
      modularBit (value : ZMod (2 ^ new)) bit := by
  let zero : Fin old := ⟨0, ho⟩
  have hs : modularBit ((value >>> bit.val : ℤ) : ZMod (2 ^ old)) zero =
      modularBit (value : ZMod (2 ^ old)) ⟨min bit.val (old - 1), by omega⟩ := by
    simpa only [zero, Nat.add_zero] using modularBit_signedRightShift_width ho hFit bit.val zero
  rw [← hs, modularBit_intCast, modularBit_intCast]
  simp [signedModularBit, zero, Int.shiftRight_eq_div_pow]

/-- A fraction field starts one bit after the beginning of its leaf record. -/
def neffLeafPayloadAddress (q : ℕ) (field : Fin 3) (bit : Fin (2 ^ q)) :
    Fin (neffRealSplitRecordWidth q) :=
  ⟨1 + (field.val * 2 ^ q + bit.val), Nat.add_lt_add_left (block_address_lt field bit) 1⟩

/-- Nonempty records use the ordinary three-field fraction layout after the flag. -/
theorem neffLeafPayloadAddress_read {q : ℕ} (record : Option GaussianFraction)
    (field : Fin 3) (bit : Fin (2 ^ q)) :
    neffRealSplitRecordBit record (neffLeafPayloadAddress q field bit) =
      match record with
      | none => false
      | some u => modularBit (gaussianFractionInputWord u (GaussianFraction.ofInt 0 0) field.val :
          ZMod (2 ^ (2 ^ q))) bit := by
  cases record with
  | none => rfl
  | some u =>
    have hz : (neffLeafPayloadAddress q field bit).val ≠ 0 := by
      change 1 + (field.val * 2 ^ q + bit.val) ≠ 0
      omega
    rw [neffRealSplitRecordBit, dite_eq_right hz]
    simpa only [neffLeafPayloadAddress, Nat.add_sub_cancel_left] using
      gaussianFractionRecordBits_at u field bit

/-- Copy flags and select the same old bit or the field's sign bit. -/
def neffLeafResizeRoute (q₀ q base wire : ℕ) : AddressedGate :=
  let row := wire / neffRealSplitRecordWidth q
  let bit := wire % neffRealSplitRecordWidth q
  let n₀ := 2 ^ q₀
  let n := 2 ^ q
  if bit = 0 then .copy (base + row * neffRealSplitRecordWidth q₀)
  else
    let slot := bit - 1
    .copy (base + (row * neffRealSplitRecordWidth q₀ +
      (1 + (slot / n * n₀ + min (slot % n) (n₀ - 1)))))

/-- Resize a contiguous sequence from an arbitrary source offset into the leading result prefix. -/
abbrev neffLeafResize (source : LayerSchedule) (q₀ q base rows : ℕ) : LayerSchedule :=
  source.routeInto (bitSource (rows * neffRealSplitRecordWidth q)) (neffLeafResizeRoute q₀ q base)

private theorem neffLeafResizeRoute_read {q₀ q base rows : ℕ} (read : ℕ → Bool)
    (records : Fin rows → Option GaussianFraction)
    (hRead : NeffLeafRegisterReader (q := q₀) (fun i => read (base + i)) records)
    (hFit : ∀ row u, records row = some u → NeffLeafFieldsFit q₀ u)
    (row : Fin rows) (bit : Fin (neffRealSplitRecordWidth q)) :
    (neffLeafResizeRoute q₀ q base (row.val * neffRealSplitRecordWidth q + bit.val)).eval read =
      neffRealSplitRecordBit (records row) bit := by
  simp only [neffLeafResizeRoute, block_address_div row bit, block_address_mod row bit]
  by_cases hz : bit.val = 0
  · rw [ite_eq_left hz, AddressedGate.eval, show bit = 0 from Fin.ext hz,
      neffRealSplitRecordBit_zero]
    simpa only [Fin.val_zero, Nat.add_zero, neffRealSplitRecordBit_zero] using hRead row 0
  · let pos : Fin (3 * 2 ^ q) := ⟨bit.val - 1, by
      have h := bit.isLt
      change bit.val < 1 + 3 * 2 ^ q at h
      omega⟩
    obtain ⟨field, k, hpos⟩ := exists_block_address pos
    let dst := neffLeafPayloadAddress q field k
    have hd : bit = dst := Fin.ext (by
      change bit.val - 1 = field.val * 2 ^ q + k.val at hpos
      change bit.val = 1 + (field.val * 2 ^ q + k.val)
      omega)
    rw [ite_eq_right hz, hd]
    have hd' : dst.val - 1 = field.val * 2 ^ q + k.val := Nat.add_sub_cancel_left _ _
    rw [hd', block_address_div field k, block_address_mod field k, AddressedGate.eval]
    let i : Fin (2 ^ q₀) := ⟨min k.val (2 ^ q₀ - 1), by
      have hn := Nat.two_pow_pos q₀
      omega⟩
    change read (base + (row.val * neffRealSplitRecordWidth q₀ +
      (neffLeafPayloadAddress q₀ field i).val)) =
        neffRealSplitRecordBit (records row) (neffLeafPayloadAddress q field k)
    have hs := hRead row (neffLeafPayloadAddress q₀ field i)
    change read (base + (row.val * neffRealSplitRecordWidth q₀ +
      (neffLeafPayloadAddress q₀ field i).val)) = _ at hs
    rw [hs, neffLeafPayloadAddress_read, neffLeafPayloadAddress_read]
    cases h : records row with
    | none => rfl
    | some u => exact modularBit_neffResize (Nat.two_pow_pos q₀) ((hFit row u h).field field) k

/-- The widened bank encodes the same optional fractions in the same order. -/
theorem neffLeafResize_read {source : LayerSchedule} {q₀ q base rows : ℕ}
    (input : Fin source.literalCount → Bool) (records : Fin rows → Option GaussianFraction)
    (hRead : NeffLeafRegisterReader (q := q₀)
      (fun i => source.contents input source.depth (base + i)) records)
    (hFit : ∀ row u, records row = some u → NeffLeafFieldsFit q₀ u) :
    let S := neffLeafResize source q₀ q base rows
    NeffLeafRegisterReader (q := q) (S.contents input S.depth) records := by
  intro S row bit
  let T := bitSource (rows * neffRealSplitRecordWidth q)
  let i : Fin T.literalCount := ⟨row.val * neffRealSplitRecordWidth q + bit.val,
    block_address_lt row bit⟩
  change (source.routeInto T (neffLeafResizeRoute q₀ q base)).contents input _ i.val = _
  rw [LayerSchedule.routeInto_contents, bitSource_contents _ i]
  exact neffLeafResizeRoute_read (source.contents input source.depth) records hRead hFit row bit

/-- The resize accounts for the flag before decoding any field or bit address. -/
theorem neffLeafResize_directory {source : List Bool → LayerSchedule} (hs : LayerDirectory source)
    {q₀ q base rows : List Bool → ℕ} (h₀ : UnaryFn q₀) (hq : UnaryFn q)
    (hb : DirectoryNat base) (hr : DirectoryNat rows) :
    LayerDirectory (fun x => neffLeafResize (source x) (q₀ x) (q x) (base x) (rows x)) := by
  let n₀ := DirectoryNat.twoPow h₀
  let n := DirectoryNat.twoPow hq
  let c := DirectoryNat.constant
  let w₀ := (c 1).add ((c 3).mul n₀)
  let w := (c 1).add ((c 3).mul n)
  apply hs.routeInto (LayerDirectory.source (hr.mul w))
  intro shape _ wire hp _ hw
  let row := hw.div (w.comp hp)
  let bit := hw.mod (w.comp hp)
  let start := (hb.comp hp).add (row.mul (w₀.comp hp))
  let slot := bit.sub (c 1)
  let field := slot.div (n.comp hp)
  let width := n₀.comp hp
  let oldBit := (slot.mod (n.comp hp)).min (width.sub (c 1))
  exact .branch (bit.eq (c 0)) (.copy start)
    (.copy ((hb.comp hp).add ((row.mul (w₀.comp hp)).add
      ((c 1).add ((field.mul width).add oldBit)))))

end RelativizedClasses
