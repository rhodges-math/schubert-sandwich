import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.MergeNetwork.PairReadout
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.Stable.TensorReadout
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.MergeNetwork.Payload

/-! # Activity bits and coordinate slices of a fixed-capacity tensor bank -/

namespace RelativizedClasses

/-- An active row has a leading true bit followed by its coordinate encoding. -/
def signMergeActivePayload {A : Type*} {w : ℕ} (encode : A → Fin w → Bool) (a : A)
    (b : Fin (w + 1)) : Bool :=
  if h : b.val = 0 then true else encode a ⟨b.val - 1, by have := b.isLt; omega⟩

/-- The parent encoder concatenates the two encodings behind one activity bit. -/
def signMergeTensorEncoding {A I J : Type*} {w : ℕ}
    (left : (I → A) → Fin w → Bool) (right : (J → A) → Fin w → Bool)
    (x : I ⊕ J → A) (b : Fin (w + w + 1)) : Bool :=
  if h : b.val = 0 then true
  else if hb : b.val ≤ w then left (x ∘ Sum.inl) ⟨b.val - 1, by have := b.isLt; omega⟩
  else right (x ∘ Sum.inr) ⟨b.val - w - 1, by have := b.isLt; omega⟩

/-- For active child rows, the physical tensor row is their concatenated encoding. -/
theorem signTensorPayload_activeRow {A I J : Type*} {k w : ℕ}
    (left : (I → A) → Fin w → Bool) (right : (J → A) → Fin w → Bool)
    (x : I → A) (y : J → A) (l r : Fin (k * (w + 1)) → Bool)
    (slot : Fin (k * k)) (bit : Fin (w + w + 1))
    (hl : ∀ b : Fin (w + 1), l ⟨(signTensorPair slot).1.val * (w + 1) + b.val,
      block_address_lt (signTensorPair slot).1 b⟩ = signMergeActivePayload left x b)
    (hr : ∀ b : Fin (w + 1), r ⟨(signTensorPair slot).2.val * (w + 1) + b.val,
      block_address_lt (signTensorPair slot).2 b⟩ = signMergeActivePayload right y b) :
    (signTensorPayload k k w w).circuit.eval (signTensorPayloadInputs l r)
      ⟨slot.val * (w + w + 1) + bit.val, block_address_lt slot bit⟩ =
    signMergeTensorEncoding left right (Sum.elim x y) bit := by
  rw [signTensorPayload_eval]
  dsimp only
  unfold signMergeTensorEncoding
  by_cases h0 : bit.val = 0
  · rw [ite_eq_left h0, dite_eq_left h0, hl 0, hr 0]
    rfl
  · rw [ite_eq_right h0, dite_eq_right h0]
    by_cases hw : bit.val ≤ w
    · let b : Fin (w + 1) := ⟨bit.val, Nat.lt_succ_of_le hw⟩
      rw [dite_eq_left hw, dite_eq_left hw, hl b, signMergeActivePayload, dite_eq_right h0]
      rfl
    · let b : Fin (w + 1) := ⟨bit.val - w, by have := bit.isLt; omega⟩
      rw [dite_eq_right hw, dite_eq_right hw, hr b, signMergeActivePayload]
      have hpos : bit.val - w ≠ 0 := by omega
      rw [dite_eq_right hpos]
      rfl

end RelativizedClasses
