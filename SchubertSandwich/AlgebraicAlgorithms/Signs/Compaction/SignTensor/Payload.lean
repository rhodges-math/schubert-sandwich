import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RegisterBanks

/-! # Tensor-product query and pattern payloads in fixed child slots -/

namespace RelativizedClasses

open Complexity

/-- The child payloads each begin with an activity bit, followed by a fixed slice. -/
abbrev signTensorPayloadSource (left right L R : ℕ) : LayerSchedule :=
  bitSource (left * (L + 1) + right * (R + 1))

/-- Each pair has the child activity conjunction and both payload slices in order. -/
def signTensorPayloadRoute (left right L R wire : ℕ) : AddressedGate :=
  let width := L + R + 1
  let pair := wire / width
  let bit := wire % width
  let l := pair / right * (L + 1)
  let r := left * (L + 1) + pair % right * (R + 1)
  if bit = 0 then .conj l r
  else if bit ≤ L then .copy (l + bit)
  else .copy (r + (bit - L))

/-- Pack each pair in row-major order with the conjunction of the activity bits followed by the left
and right payloads. -/
abbrev signTensorPayload (left right L R : ℕ) : LayerSchedule :=
  (signTensorPayloadSource left right L R).routeInto (bitSource (left * right * (L + R + 1)))
    (signTensorPayloadRoute left right L R)

/-- The pair enumeration is row major, with right child index varying fastest. -/
def signTensorPair {left right : ℕ} (slot : Fin (left * right)) : Fin left × Fin right :=
  let hr := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt slot.isLt)
  ⟨⟨slot.val / right, (Nat.div_lt_iff_lt_mul hr).mpr slot.isLt⟩,
    ⟨slot.val % right, Nat.mod_lt _ hr⟩⟩

/-- Decoding the row-major address `l * right + r` recovers the original child indices. -/
theorem signTensorPair_index {left right : ℕ} (l : Fin left) (r : Fin right) :
    signTensorPair (⟨l.val * right + r.val, block_address_lt l r⟩ : Fin (left * right)) = (l,
      r) := by
  apply Prod.ext
  · exact Fin.ext (block_address_div l r)
  · exact Fin.ext (block_address_mod l r)

/-- Put the two independent packed tables in consecutive source banks. -/
def signTensorPayloadInputs {left right L R : ℕ}
    (l : Fin (left * (L + 1)) → Bool) (r : Fin (right * (R + 1)) → Bool)
    (i : Fin (signTensorPayloadSource left right L R).literalCount) : Bool :=
  if hi : i.val < left * (L + 1) then l ⟨i.val, hi⟩
  else r ⟨i.val - left * (L + 1), by
    have hb := i.isLt
    change i.val < left * (L + 1) + right * (R + 1) at hb
    omega⟩

private theorem tensorPayloadReadLeft {left right L R : ℕ}
    (l : Fin (left * (L + 1)) → Bool) (r : Fin (right * (R + 1)) → Bool)
    (i : Fin left) (b : Fin (L + 1)) :
    (signTensorPayloadSource left right L R).contents (signTensorPayloadInputs l r) 0
      (i.val * (L + 1) + b.val) = l ⟨i.val * (L + 1) + b.val, block_address_lt i b⟩ := by
  rw [bitSource_contents (i := ⟨_, (block_address_lt i b).trans_le (Nat.le_add_right _ _)⟩)]
  exact dite_eq_left (block_address_lt i b)

private theorem tensorPayloadReadRight {left right L R : ℕ}
    (l : Fin (left * (L + 1)) → Bool) (r : Fin (right * (R + 1)) → Bool)
    (j : Fin right) (b : Fin (R + 1)) :
    (signTensorPayloadSource left right L R).contents (signTensorPayloadInputs l r) 0
      (left * (L + 1) + (j.val * (R + 1) + b.val)) =
    r ⟨j.val * (R + 1) + b.val, block_address_lt j b⟩ := by
  rw [bitSource_contents (i := ⟨_, Nat.add_lt_add_left (block_address_lt j b) _⟩)]
  simp only [signTensorPayloadInputs, dite_eq_right (show
    ¬ left * (L + 1) + (j.val * (R + 1) + b.val) < left * (L + 1) by omega),
    Nat.add_sub_cancel_left]

/-- The fixed pairing reads exactly the active flag and two child coordinate slices. -/
theorem signTensorPayload_eval {left right L R : ℕ}
    (l : Fin (left * (L + 1)) → Bool) (r : Fin (right * (R + 1)) → Bool)
    (slot : Fin (left * right)) (bit : Fin (L + R + 1)) :
    let i := (signTensorPair slot).1
    let j := (signTensorPair slot).2
    let lread (b : Fin (L + 1)) := l ⟨i.val * (L + 1) + b.val, block_address_lt i b⟩
    let rread (b : Fin (R + 1)) := r ⟨j.val * (R + 1) + b.val, block_address_lt j b⟩
    (signTensorPayload left right L R).circuit.eval (signTensorPayloadInputs l r)
      ⟨slot.val * (L + R + 1) + bit.val, block_address_lt slot bit⟩ =
    if bit.val = 0 then lread 0 && rread 0
    else if hb : bit.val ≤ L then lread ⟨bit.val, Nat.lt_succ_of_le hb⟩
    else rread ⟨bit.val - L, by have := bit.isLt; omega⟩ := by
  intro i j lread rread
  let k : Fin (left * right * (L + R + 1)) :=
    ⟨slot.val * (L + R + 1) + bit.val, block_address_lt slot bit⟩
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents (i := k)]
  change (signTensorPayloadRoute left right L R
    (slot.val * (L + R + 1) + bit.val)).eval _ = _
  simp only [signTensorPayloadRoute, block_address_div slot bit, block_address_mod slot bit]
  by_cases hb : bit.val = 0
  · rw [ite_eq_left hb, ite_eq_left hb, AddressedGate.eval]
    rw [show slot.val / right * (L + 1) = i.val * (L + 1) + (0 : Fin (L + 1)).val by simp [i,
      signTensorPair],
      show left * (L + 1) + slot.val % right * (R + 1) =
        left * (L + 1) + (j.val * (R + 1) + (0 : Fin (R + 1)).val) by simp [j, signTensorPair],
      tensorPayloadReadLeft, tensorPayloadReadRight]
  · rw [ite_eq_right hb, ite_eq_right hb]
    by_cases ht : bit.val ≤ L
    · rw [ite_eq_left ht, dite_eq_left ht, AddressedGate.eval]
      exact tensorPayloadReadLeft l r i ⟨bit.val, Nat.lt_succ_of_le ht⟩
    · rw [ite_eq_right ht, dite_eq_right ht, AddressedGate.eval, Nat.add_assoc]
      exact tensorPayloadReadRight l r j ⟨bit.val - L, by have h := bit.isLt; omega⟩

/-- The schedule that joins the two child payloads has a polynomial-time directory. -/
theorem signTensorPayloadDirectory {left right L R : List Bool → ℕ}
    (hl : DirectoryNat left) (hr : DirectoryNat right) (hL : DirectoryNat L) (hR : DirectoryNat R) :
    LayerDirectory (fun x => signTensorPayload (left x) (right x) (L x) (R x)) := by
  let one := DirectoryNat.constant 1
  let l := hl.mul (hL.add one)
  let r := hr.mul (hR.add one)
  let w := (hL.add hR).add one
  apply (LayerDirectory.source (l.add r)).routeInto (LayerDirectory.source ((hl.mul hr).mul w))
  intro shape layer wire hs _ hw
  let N := hr.comp hs
  let a := hL.comp hs
  let b := hR.comp hs
  let W := w.comp hs
  let pair := hw.div W
  let bit := hw.mod W
  let i := (pair.div N).mul (a.add one)
  let j := (l.comp hs).add ((pair.mod N).mul (b.add one))
  exact .branch (bit.eq (DirectoryNat.constant 0)) (.conj i j)
    (.branch (bit.le a) (.copy (i.add bit)) (.copy (j.add (bit.sub a))))

end RelativizedClasses
