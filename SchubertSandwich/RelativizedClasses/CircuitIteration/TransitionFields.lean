import SchubertSandwich.RelativizedClasses.CircuitIteration.OrbitEncoding
import SchubertSandwich.RelativizedClasses.CircuitIteration.TransitionRows

/-! # Polynomial-time arithmetic for fixed machine transition data -/

namespace RelativizedClasses.CircuitIteration

open Complexity

/-- Effective arithmetic fields are preserved by pointwise equality of literal families. -/
theorem InputBitFn.of_eq {A B : List Bool → InputBit} (h : InputBitFn A)
    (he : ∀ x, A x = B x) : InputBitFn B :=
  ⟨h.tag.of_eq fun x => congrArg InputBit.tag (he x),
    h.index.of_eq fun x => congrArg InputBit.index (he x)⟩

/-- A unary address can select among any fixed finite family of polynomial-time values. -/
theorem unary_select_fin {n : ℕ} {I D : List Bool → ℕ}
    {table : Fin n → List Bool → ℕ}
    (hI : UnaryFn I) (hD : UnaryFn D) (ht : ∀ j, UnaryFn (table j)) :
    UnaryFn (fun x => if h : I x < n then table ⟨I x, h⟩ x else D x) := by
  induction n generalizing I with
  | zero =>
    refine hD.of_eq ?_
    intro x
    rw [dite_eq_right (Nat.not_lt_zero _)]
  | succ n ih =>
    have hnext := ih (hI.sub (UnaryFn.const 1)) (table := fun j => table j.succ)
      (fun j => ht j.succ)
    refine (UnaryFn.ite (FPPred.eq hI (UnaryFn.const 0)) (ht 0) hnext).of_eq ?_
    intro x
    cases I x with
    | zero => simp only [ite_true, Nat.zero_lt_succ, dite_true, Fin.mk_zero]
    | succ j =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, Nat.succ_lt_succ_iff]
      split <;> rfl

/-- All arithmetic fields of the fixed finite control table are polynomial-time. -/
theorem controlTuple_field_unary {k : ℕ} (M : TM k) (f : ReadTuple M → ℕ)
    {I : List Bool → ℕ} (hI : UnaryFn I) :
    UnaryFn (fun x => f (controlTupleAt M (I x))) := by
  refine (unary_select_fin (table := fun i _ => f ((readTupleIndex M).symm i))
    hI (UnaryFn.const (f ⟨M.qhalt, fun _ => Γ.blank⟩))
    (fun a => UnaryFn.const (f ((readTupleIndex M).symm a)))).of_eq ?_
  intro x
  unfold controlTupleAt
  split <;> rfl

/-- A bounded tape coordinate of the control table is selected in polynomial time. -/
theorem controlTuple_tape_field_unary {k : ℕ} (M : TM k)
    (f : ReadTuple M → Fin (k + 2) → ℕ) {I : List Bool → ℕ}
    {T : List Bool → Fin (k + 2)} (hI : UnaryFn I) (hT : UnaryFn (fun x => (T x).val)) :
    UnaryFn (fun x => f (controlTupleAt M (I x)) (T x)) := by
  refine (unary_select_fin (table := fun t x => f (controlTupleAt M (I x)) t)
    hT (UnaryFn.const 0) (fun t => controlTuple_field_unary M (fun r => f r t) hI)).of_eq ?_
  intro x
  rw [dite_eq_left (T x).isLt]

/-- The high part of a candidate index selects its fixed machine read tuple. -/
theorem candidateControl_unary {k : ℕ} {W R : List Bool → ℕ}
    (hW : UnaryFn W) (hR : UnaryFn R) :
    UnaryFn (fun x => R x / W x ^ (k + 2)) :=
  hR.div (hW.pow_const _)

/-- Every head address is extracted by polynomial-time division by a fixed-degree power. -/
theorem candidateHead_unary {k : ℕ} {W R : List Bool → ℕ}
    {T : List Bool → Fin (k + 2)} (hW : UnaryFn W) (hR : UnaryFn R)
    (hpos : ∀ x, 0 < W x) (hT : UnaryFn (fun x => (T x).val)) :
    UnaryFn (fun x => candidateHead k (W x) (R x) (T x).val) := by
  have hu := hW.pow_const (k + 2)
  have hp := UnaryFn.pow_of_le hW hT hu
    (fun x => Nat.pow_le_pow_right (hpos x) (T x).isLt.le)
  exact ((hR.mod hu).div hp).mod hW

/-- Symbol keys preserve the bit convention used by the finite tape words. -/
def symbolKey : Γ → ℕ
  | .zero => 0
  | .one => 1
  | .blank => 2
  | .start => 3

/-- The first (high) bit is tested by dividing by two, the second by taking the remainder. -/
def keyBit (key bit : ℕ) : Bool := if bit = 0 then decide (key / 2 = 1) else decide (key % 2 = 1)

/-- Reading a symbol key matches the corresponding value in the two-bit encoding. -/
theorem keyBit_eq (g : Γ) (i : Fin 2) : keyBit (symbolKey g) i.val = tapeSymbolBit g i := by
  have hi : i = 0 ∨ i = 1 := by
    exact Or.imp Fin.ext Fin.ext (show i.val = 0 ∨ i.val = 1 by have := i.isLt; omega)
  rcases hi with rfl | rfl <;> cases g <;> decide

/-- Comparing the two-bit key at an indexed bit is polynomial time. -/
theorem keyBit_fpPred {V B : List Bool → ℕ} (hV : UnaryFn V) (hB : UnaryFn B) :
    FPPred (fun x => keyBit (V x) (B x) = true) := by
  have hs := FPPred.eq hB (UnaryFn.const 0)
  have hd := FPPred.eq (hV.div (UnaryFn.const 2)) (UnaryFn.const 1)
  have hr := FPPred.eq (hV.mod (UnaryFn.const 2)) (UnaryFn.const 1)
  refine ((hs.and hd).or (hs.not.and hr)).of_iff fun x => ?_
  by_cases h : B x = 0 <;> simp [keyBit, h]

/-- The no-write option has the distinguished value four. -/
def writeKey (g : Option Γ) : ℕ := g.elim 4 symbolKey

/-- Three natural values encode head directions. -/
def directionKey : Dir3 → ℕ
  | .left => 0
  | .right => 1
  | .stay => 2

/-- Head motion on the numeric addresses is polynomial-time. -/
theorem moveAddress_unary {P : List Bool → ℕ} {D : List Bool → Dir3}
    (hP : UnaryFn P) (hD : UnaryFn (fun x => directionKey (D x))) :
    UnaryFn (fun x => moveAddress (D x) (P x)) := by
  refine (UnaryFn.ite (FPPred.eq hD (UnaryFn.const 0)) (hP.sub (UnaryFn.const 1))
    (UnaryFn.ite (FPPred.eq hD (UnaryFn.const 1)) (hP.add (UnaryFn.const 1)) hP)).of_eq ?_
  intro x
  cases D x <;> rfl

/-- Numeric addresses of tape cells are polynomial-time in all coordinates. -/
theorem cellWire_unary (states : ℕ) {W T C B : List Bool → ℕ} (hW : UnaryFn W)
    (hT : UnaryFn T) (hC : UnaryFn C) (hB : UnaryFn B) :
    UnaryFn (fun x => cellWire states (W x) (T x) (C x) (B x)) :=
  (UnaryFn.const (1 + states)).add (hB.add ((UnaryFn.const 3).mul (hC.add (hW.mul hT))))

end RelativizedClasses.CircuitIteration
