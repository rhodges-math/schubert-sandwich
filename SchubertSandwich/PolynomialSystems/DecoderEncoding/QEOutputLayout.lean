import SchubertSandwich.PolynomialSystems.DecoderEncoding.QELiteralAddress

/-! # Indexed slots in the padded quantifier-elimination output -/

namespace PolynomialSystems

local notation "outAtomWord" => PolynomialSystems.outputAtomWord
local notation "bitsOf" => PolynomialSystems.fixedNatBits
local notation "coeffBits" => PolynomialSystems.signedBits
local notation "signCode" => PolynomialSystems.signTag

/-- One atom's presence tag and its fixed sign and coefficient fields. -/
def qeOutputAtomStride (factor inputWidth : ℕ) : ℕ :=
  1 + (3 + (factor + 1) * ((inputWidth + 1) * factor + 1))

/-- One clause's presence tag and its fixed atom slots. -/
def qeOutputClauseStride (factor inputWidth : ℕ) : ℕ :=
  1 + factor * qeOutputAtomStride factor inputWidth

private theorem equalLengths_flatten {α : Type*} {n stride : ℕ} (blocks : Fin n → List α)
    (h : ∀ i, (blocks i).length = stride) : (List.ofFn blocks).flatten.length = n * stride := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, h 0,
      ih (fun i => blocks i.succ) (fun i => h i.succ), Nat.succ_mul n stride, Nat.add_comm]

private theorem readUniformBlock {α : Type*} {n stride : ℕ} (blocks : Fin n → List α)
    (h : ∀ i, (blocks i).length = stride) (i : Fin n) {offset : ℕ} (hoff : offset < stride) :
    (List.ofFn blocks).flatten[i.val * stride + offset]? = (blocks i)[offset]? := by
  exact flatten_ofFn_cell blocks h i offset hoff

private theorem outAtomWord_length (factor width : ℕ) (a : UnivariateSignAtom) :
    (outAtomWord factor width a).length = 3 + (factor + 1) * (width + 1) := by
  change (bitsOf 3 (signCode a.sign) ++ (List.ofFn fun i : Fin (factor + 1) =>
    coeffBits width (a.polynomial.coeff i)).flatten).length = _
  rw [List.length_append, equalLengths_flatten (stride := width + 1)]
  · simp [qeFixedBits_eq]
  · intro j
    simp [qeSignedBits_eq, qeFixedBits_eq]

/-- A padded atom slot stores a presence bit followed by the atom fields. -/
def qeOutputAtomSlot (factor inputWidth : ℕ) (a : Option UnivariateSignAtom) : List Bool :=
  let width := (inputWidth + 1) * factor
  match a with
  | none => false :: List.replicate (3 + (factor + 1) * (width + 1)) false
  | some a => true :: outAtomWord factor width a

private theorem atomSlot_length (factor inputWidth : ℕ) (a : Option UnivariateSignAtom) :
    (qeOutputAtomSlot factor inputWidth a).length = qeOutputAtomStride factor inputWidth := by
  cases a <;> simp [qeOutputAtomSlot, qeOutputAtomStride, outAtomWord_length, Nat.add_comm]

private def clauseSlot (factor inputWidth : ℕ) (c : Option (List UnivariateSignAtom)) : List Bool :=
  c.isSome :: (List.ofFn fun j : Fin factor =>
    qeOutputAtomSlot factor inputWidth (c.bind (fun row => row[j.val]?))).flatten

private theorem clauseSlot_length (factor inputWidth : ℕ) (c : Option (List UnivariateSignAtom)) :
    (clauseSlot factor inputWidth c).length = qeOutputClauseStride factor inputWidth := by
  unfold clauseSlot qeOutputClauseStride
  rw [List.length_cons, equalLengths_flatten (stride := qeOutputAtomStride factor inputWidth)]
  · exact Nat.add_comm _ _
  · intro j
    exact atomSlot_length _ _ _

/-- The elimination output has exactly the length of its padded clause slots. -/
theorem RealQEOutput.outputWord_length_clauseStride (output : RealQEOutput) (factor
    inputWidth : ℕ) :
    (output.outputWord factor inputWidth).length = factor * qeOutputClauseStride factor
      inputWidth :=
  equalLengths_flatten _ (fun _ => clauseSlot_length _ _ _)

/-- Read an atom slot at its clause and atom coordinates in the padded result. -/
theorem RealQEOutput.outputWord_atomSlot (output : RealQEOutput) (factor inputWidth : ℕ)
    (c a : Fin factor) {offset : ℕ} (h : offset < qeOutputAtomStride factor inputWidth) :
    (output.outputWord factor inputWidth)[c.val * qeOutputClauseStride factor inputWidth +
        (1 + a.val * qeOutputAtomStride factor inputWidth + offset)]? =
      (qeOutputAtomSlot factor inputWidth (output[c.val]?.bind (fun row =>
        row[a.val]?)))[offset]? := by
  let stride := qeOutputAtomStride factor inputWidth
  have hp : a.val * stride + offset < factor * stride := by
    calc
      _ < (a.val + 1) * stride := by rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left h _
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt a.isLt)
  have hrow : 1 + a.val * stride + offset < qeOutputClauseStride factor inputWidth := by
    unfold qeOutputClauseStride
    change 1 + a.val * stride + offset < 1 + factor * stride
    omega
  change (List.ofFn (fun i : Fin factor => clauseSlot factor inputWidth output[i.val]?)).flatten[_]?
    = _
  rw [readUniformBlock _ (fun _ => clauseSlot_length _ _ _) c hrow]
  unfold clauseSlot
  rw [show 1 + a.val * stride + offset = (a.val * stride + offset).succ by omega,
    List.getElem?_cons_succ]
  exact readUniformBlock _ (fun _ => atomSlot_length _ _ _) a h

/-- The output word exposes a signed coefficient bit of any present atom by its exact address. -/
theorem RealQEOutput.outputWord_coefficient (output : RealQEOutput) (factor inputWidth : ℕ)
    (c : Fin output.length) (a : Fin (output.get c).length) (hc : c.val < factor)
    (ha : a.val < factor) (i : Fin (factor + 1)) (bit : Fin ((inputWidth + 1) * factor + 1)) :
    let stride := (inputWidth + 1) * factor + 1
    (output.outputWord factor inputWidth)[c.val * qeOutputClauseStride factor inputWidth +
        (1 + a.val * qeOutputAtomStride factor inputWidth + (1 + 3 + i.val * stride + bit.val))]? =
      some (signedCoefficientBit (((output.get c).get a).polynomial.coeff i.val) bit.val) := by
  let width := (inputWidth + 1) * factor
  let stride := width + 1
  let atom := (output.get c).get a
  have hslot : i.val * stride + bit.val < (factor + 1) * stride := calc
    _ < (i.val + 1) * stride := by
      exact (Nat.add_lt_add_left bit.isLt (i.val * stride)).trans_eq
        (by rw [Nat.add_mul i.val 1 stride, one_mul])
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)
  have hbit : 1 + 3 + i.val * stride + bit.val < qeOutputAtomStride factor inputWidth := by
    unfold qeOutputAtomStride
    change _ < 1 + (3 + (factor + 1) * stride)
    omega
  dsimp only
  rw [output.outputWord_atomSlot factor inputWidth ⟨c.val, hc⟩ ⟨a.val, ha⟩ hbit]
  dsimp only
  have hp : output[c.val]?.bind (fun row => row[a.val]?) = some atom := by
    rw [List.getElem?_eq_getElem c.isLt, Option.bind_some]
    exact List.getElem?_eq_getElem a.isLt
  rw [hp]
  change (true :: outAtomWord factor width atom)[1 + 3 + i.val * stride + bit.val]? = _
  rw [show 1 + 3 + i.val * stride + bit.val = (3 + (i.val * stride + bit.val)).succ by omega,
    List.getElem?_cons_succ]
  change (bitsOf 3 (signCode atom.sign) ++ (List.ofFn fun j : Fin (factor + 1) =>
    coeffBits width (atom.polynomial.coeff j)).flatten)[3 + (i.val * stride + bit.val)]? = _
  have hlen : (bitsOf 3 (signCode atom.sign)).length = 3 := by simp [qeFixedBits_eq]
  rw [List.getElem?_append_right (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left]
  rw [readUniformBlock _ (fun _ => by simp [qeSignedBits_eq, qeFixedBits_eq, width,
    Nat.add_comm]) i bit.isLt, qeSignedBits_eq]
  rcases bit with ⟨(_ | j), hj⟩
  · rfl
  · rw [List.getElem?_cons_succ, qeFixedBits_bit _ _ _ (by omega)]
    rfl

end PolynomialSystems
