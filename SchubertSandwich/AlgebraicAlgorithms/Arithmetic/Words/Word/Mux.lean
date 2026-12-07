import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ScheduleRouting

/-! # Pick one of two bit streams by a common flag -/

namespace RelativizedClasses

/-- The first layer copies both alternatives and makes both selector polarities. -/
def wordMuxLoad (n wire : ℕ) : AddressedGate :=
  if wire = 0 then .copy 0 else if wire = 1 then .neg 0 else
    if wire < 2 + 2 * n then .copy (wire - 1) else .constant false

/-- The second layer masks each alternative by its selector polarity. -/
def wordMuxMask (n wire : ℕ) : AddressedGate :=
  if wire < n then .conj 0 (2 + wire)
  else if wire < 2 * n then .conj 1 (2 + wire)
  else .constant false

/-- Three layers implement a common selector followed by its chosen stream.
The input consists of the selector, the true stream, and the false stream. -/
abbrev wordMuxSchedule (n : ℕ) : LayerSchedule where
  width := 2 + 2 * n
  depth := 3
  literalCount := 1 + 2 * n
  resultCount := n
  literalCount_le := by omega
  resultCount_le := by omega
  gate layer wire :=
    if layer = 0 then wordMuxLoad n wire
    else if layer = 1 then wordMuxMask n wire
    else .disj wire (n + wire)

/-- Pack the selector and operands in consecutive input slots. -/
def wordMuxInputs {n : ℕ} (b : Bool) (left right : Fin n → Bool)
    (i : Fin (1 + 2 * n)) : Bool :=
  if _hzero : i.val = 0 then b else
    if h : i.val - 1 < n then left ⟨i.val - 1, h⟩ else right ⟨i.val - 1 - n, by omega⟩

/-- Every output bit is the corresponding bit from the same chosen stream. -/
theorem wordMuxSchedule_eval {n : ℕ} (flag : Bool) (left right : Fin n → Bool) (i : Fin n) :
    (wordMuxSchedule n).circuit.eval (wordMuxInputs flag left right) i =
      if flag then left i else right i := by
  let S := wordMuxSchedule n
  let args := wordMuxInputs flag left right
  have h0 : S.contents args 0 0 = flag := by
    have h : 0 < S.literalCount := by change 0 < 1 + 2 * n; omega
    rw [LayerSchedule.contents, dite_eq_left h]
    rfl
  have hCopy : S.contents args 1 0 = flag := by
    have h : 0 < S.depth ∧ 0 < S.width := by
      change 0 < 3 ∧ 0 < 2 + 2 * n
      omega
    rw [LayerSchedule.contents, ite_eq_left h]
    exact h0
  have hNot : S.contents args 1 1 = (!flag) := by
    have h : 0 < S.depth ∧ 1 < S.width := by
      change 0 < 3 ∧ 1 < 2 + 2 * n
      omega
    rw [LayerSchedule.contents, ite_eq_left h]
    change (!(S.contents args 0 0)) = _
    rw [h0]
  have inputLeft : S.contents args 0 (1 + i.val) = left i := by
    have hi : 1 + i.val < S.literalCount := by change 1 + i.val < 1 + 2 * n; omega
    rw [LayerSchedule.contents, dite_eq_left hi]
    change (if _hzero : 1 + i.val = 0 then _ else
      if h : 1 + i.val - 1 < n then left ⟨_, h⟩ else _) = _
    have h : 1 + i.val - 1 < n := by omega
    rw [dite_eq_right (by omega), dite_eq_left h]
    congr 1
    exact Fin.ext (Nat.add_sub_cancel_left 1 i.val)
  have inputRight : S.contents args 0 (1 + n + i.val) = right i := by
    have hi : 1 + n + i.val < S.literalCount := by change 1 + n + i.val < 1 + 2 * n; omega
    rw [LayerSchedule.contents, dite_eq_left hi]
    change (if _hzero : 1 + n + i.val = 0 then _ else
      if h : 1 + n + i.val - 1 < n then left ⟨_, h⟩ else right ⟨_, _⟩) = _
    rw [dite_eq_right (by omega)]
    have e : 1 + n + i.val - 1 = n + i.val := by omega
    simp only [e, dite_eq_right (show ¬ n + i.val < n by omega), Nat.add_sub_cancel_left]
  have copied (wire : ℕ) (h : 2 ≤ wire) (hw : wire < S.width) :
      S.contents args 1 wire = S.contents args 0 (wire - 1) := by
    conv_lhs => rw [LayerSchedule.contents]
    have hb : 0 < S.depth := by change 0 < 3; decide
    rw [ite_eq_left ⟨hb, hw⟩]
    change (wordMuxLoad n wire).eval _ = _
    rw [wordMuxLoad, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left hw, AddressedGate.eval]
  have bitLeft : S.contents args 2 i.val = (flag && left i) := by
    have hi : i.val < S.width := by change i.val < 2 + 2 * n; omega
    have hb : 1 < S.depth := by change 1 < 3; decide
    rw [LayerSchedule.contents, ite_eq_left ⟨hb, hi⟩]
    change (wordMuxMask n i.val).eval _ = _
    rw [wordMuxMask, ite_eq_left i.isLt, AddressedGate.eval, hCopy,
      copied _ (by omega) (by change 2 + i.val < 2 + 2 * n; omega),
      show 2 + i.val - 1 = 1 + i.val by omega, inputLeft]
  have bitRight : S.contents args 2 (n + i.val) = (!flag && right i) := by
    have hi : n + i.val < S.width := by change n + i.val < 2 + 2 * n; omega
    have hb : 1 < S.depth := by change 1 < 3; decide
    rw [LayerSchedule.contents, ite_eq_left ⟨hb, hi⟩]
    change (wordMuxMask n (n + i.val)).eval _ = _
    rw [wordMuxMask, ite_eq_right (by omega), ite_eq_left (by omega),
      AddressedGate.eval, hNot, copied _ (by omega) (by change 2 + (n + i.val) < 2 + 2 * n; omega),
      show 2 + (n + i.val) - 1 = 1 + n + i.val by omega, inputRight]
  rw [LayerSchedule.eval_eq_contents]
  change S.contents args 3 i.val = _
  have hi : i.val < S.width := by change i.val < 2 + 2 * n; omega
  have hb : 2 < S.depth := by change 2 < 3; decide
  rw [LayerSchedule.contents, ite_eq_left ⟨hb, hi⟩]
  change (S.contents args 2 i.val || S.contents args 2 (n + i.val)) = _
  rw [bitLeft, bitRight]
  cases flag <;> simp

end RelativizedClasses
