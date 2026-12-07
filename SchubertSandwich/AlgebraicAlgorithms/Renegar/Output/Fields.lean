import SchubertSandwich.PolynomialSystems.DecoderEncoding.QEOutputLayout
import SchubertSandwich.PolynomialSystems.Elimination.SignVectorDNF

/-! # Presence, sign, and coefficient fields of padded elimination output -/

namespace PolynomialSystems

local notation "outAtomWord" => PolynomialSystems.outputAtomWord
local notation "bitsOf" => PolynomialSystems.fixedNatBits
local notation "coeffBits" => PolynomialSystems.signedBits
local notation "signCode" => PolynomialSystems.signTag

private theorem flatten_read {α : Type*} {n width : ℕ} (fields : Fin n → List α)
    (h : ∀ i, (fields i).length = width) (i : Fin n) {offset : ℕ} (hoffset : offset < width) :
    (List.ofFn fields).flatten[i.val * width + offset]? = (fields i)[offset]? := by
  exact flatten_ofFn_cell fields h i offset hoffset

private theorem flatten_length {α : Type*} {n width : ℕ} (fields : Fin n → List α)
    (h : ∀ i, (fields i).length = width) : (List.ofFn fields).flatten.length = n * width := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, h 0,
      ih (fun j => fields j.succ) (fun j => h j.succ), Nat.succ_mul n width, Nat.add_comm]

private theorem outAtomWord_length (factor width : ℕ) (a : UnivariateSignAtom) :
    (outAtomWord factor width a).length = 3 + (factor + 1) * (width + 1) := by
  change (bitsOf 3 (signCode a.sign) ++ (List.ofFn fun i : Fin (factor + 1) =>
    coeffBits width (a.polynomial.coeff i)).flatten).length = _
  rw [List.length_append, flatten_length (width := width + 1)]
  · simp [qeFixedBits_eq]
  · intro j
    simp [qeSignedBits_eq, qeFixedBits_eq]

private theorem atomSlot_length (factor inputWidth : ℕ) (a : Option UnivariateSignAtom) :
    (qeOutputAtomSlot factor inputWidth a).length = qeOutputAtomStride factor inputWidth := by
  cases a <;> simp [qeOutputAtomSlot, qeOutputAtomStride, outAtomWord_length, Nat.add_comm]

private def clauseField (factor inputWidth : ℕ) (c : Option (List UnivariateSignAtom))
    : List Bool :=
  c.isSome :: (List.ofFn fun j : Fin factor =>
    qeOutputAtomSlot factor inputWidth (c.bind (fun row => row[j.val]?))).flatten

private theorem clauseField_length (factor inputWidth : ℕ)
    (c : Option (List UnivariateSignAtom)) :
    (clauseField factor inputWidth c).length = qeOutputClauseStride factor inputWidth := by
  unfold clauseField qeOutputClauseStride
  rw [List.length_cons, flatten_length (width := qeOutputAtomStride factor inputWidth)]
  · exact Nat.add_comm _ _
  · intro j
    exact atomSlot_length _ _ _

/-- Read the clause presence flag at the beginning of its fixed slot. -/
theorem RealQEOutput.outputWord_clausePresent (output : RealQEOutput)
    (factor inputWidth : ℕ) (c : Fin factor) :
    (output.outputWord factor inputWidth)[c.val * qeOutputClauseStride factor inputWidth]? =
      some (output[c.val]?).isSome := by
  change (List.ofFn (fun j : Fin factor => clauseField factor inputWidth
    output[j.val]?)).flatten[_]? =
    some (output[c.val]?).isSome
  have hzero : 0 < qeOutputClauseStride factor inputWidth := by
    unfold qeOutputClauseStride
    omega
  have hr := flatten_read (fun j : Fin factor => clauseField factor inputWidth output[j.val]?)
    (fun _ => clauseField_length _ _ _) c hzero
  simpa only [Nat.add_zero, clauseField, List.getElem?_cons_zero] using hr

/-- An empty atom slot has no set bits. -/
theorem qeOutputAtomSlot_none_read (factor inputWidth offset : ℕ)
    (h : offset < qeOutputAtomStride factor inputWidth) :
    (qeOutputAtomSlot factor inputWidth none)[offset]? = some false := by
  cases offset with
  | zero => rfl
  | succ k =>
    change (false :: List.replicate _ false)[k + 1]? = some false
    rw [List.getElem?_cons_succ, List.getElem?_replicate]
    have hk : k < 3 + (factor + 1) * ((inputWidth + 1) * factor + 1) := by
      unfold qeOutputAtomStride at h
      omega
    simp only [hk, ite_true]

/-- The first bit of an atom slot specifies whether the atom is present. -/
theorem qeOutputAtomSlot_present_read (factor inputWidth : ℕ) (a : Option UnivariateSignAtom) :
    (qeOutputAtomSlot factor inputWidth a)[0]? = some a.isSome := by
  cases a <;> rfl

/-- The three-bit output relation tag repeats the positive flag on both outer bits. -/
theorem qeOutputAtomSlot_ternary_read (factor inputWidth : ℕ)
    (p : Polynomial ℤ) (sign : SignType) (bit : Fin 3) :
    (qeOutputAtomSlot factor inputWidth (some ⟨p, signTypeTest sign⟩))[1 + bit.val]? =
      some (if bit.val = 1 then decide (sign = .zero) else decide (sign = .pos)) := by
  let a : UnivariateSignAtom := ⟨p, signTypeTest sign⟩
  change (true :: outAtomWord factor ((inputWidth + 1) * factor) a)[1 + bit.val]? = _
  rw [show 1 + bit.val = bit.val.succ by omega, List.getElem?_cons_succ]
  change (bitsOf 3 (signCode a.sign) ++ (List.ofFn fun i : Fin (factor + 1) =>
    coeffBits ((inputWidth + 1) * factor) (a.polynomial.coeff i)).flatten)[bit.val]? = _
  have hlen : (bitsOf 3 (signCode a.sign)).length = 3 := by simp [qeFixedBits_eq]
  rw [List.getElem?_append_left (by rw [hlen]; exact bit.isLt), qeFixedBits_bit _ _ _ bit.isLt]
  change some ((signCode (signTypeTest sign)).testBit bit.val) = _
  fin_cases bit <;> cases sign <;> decide

/-- A coefficient field of a present atom uses its sign and magnitude bits. -/
theorem qeOutputAtomSlot_coeff_read (factor inputWidth : ℕ) (a : UnivariateSignAtom)
    (degree : Fin (factor + 1)) (bit : Fin ((inputWidth + 1) * factor + 1)) :
    (qeOutputAtomSlot factor inputWidth (some a))[
      4 + (degree.val * ((inputWidth + 1) * factor + 1) + bit.val)]? =
      some (signedCoefficientBit (a.polynomial.coeff degree.val) bit.val) := by
  let width := (inputWidth + 1) * factor
  let stride := width + 1
  let i := degree.val * stride + bit.val
  change (true :: outAtomWord factor width a)[4 + i]? = _
  rw [show 4 + i = (3 + i).succ by omega, List.getElem?_cons_succ]
  change (bitsOf 3 (signCode a.sign) ++ (List.ofFn fun j : Fin (factor + 1) =>
    coeffBits width (a.polynomial.coeff j)).flatten)[3 + i]? = _
  have hlen : (bitsOf 3 (signCode a.sign)).length = 3 := by simp [qeFixedBits_eq]
  rw [List.getElem?_append_right (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left]
  change (List.ofFn fun j : Fin (factor + 1) =>
    coeffBits width (a.polynomial.coeff j)).flatten[degree.val * stride + bit.val]? = _
  rw [flatten_read _ (fun _ => by simp [qeSignedBits_eq, qeFixedBits_eq, width, Nat.add_comm])
    degree bit.isLt, qeSignedBits_eq]
  rcases bit with ⟨(_ | j), hj⟩
  · rfl
  · rw [List.getElem?_cons_succ, qeFixedBits_bit _ _ _ (by dsimp [width] at *; omega)]
    rfl

end PolynomialSystems
